import FanWindow

namespace Fan
open BatchCube BigPair Cubic

theorem descend_ok {d i v y j : ℕ} (le : i < 2^d) (lo : j < 8)
    (flag : (digit v i).testBit j = true) (test : descend d v y = true) :
    reject (digit y i-j) = true := by
  induction d generalizing i v y with
  | zero =>
    have hi : i = 0 := by simp at le; omega
    subst i
    have nv : v ≠ 0 := fun h => by simp [h,digit] at flag
    simp only [descend,Bool.or_eq_true,Nat.beq_eq,nv,false_or,last,List.all_eq_true] at test
    have hj : j ∈ [0,1,2,3,4,5,6,7] := by simp; omega
    simp only [digit,pow_zero,Nat.div_one] at flag ⊢
    have a := test j hj
    rw [← Bool.or_eq_true] at a
    change (!(v % stride).testBit j || reject (y%stride-j)) = true at a
    simpa only [flag,Bool.not_true,Bool.false_or] using a
  | succ d ih =>
    have nv : v ≠ 0 := fun h => by simp [h,digit] at flag
    simp only [descend,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true,nv,false_or] at test
    change descend d (v % stride^(2^d)) (y % stride^(2^d)) = true ∧
      descend d (v / stride^(2^d)) (y / stride^(2^d)) = true at test
    rw [pow_succ] at le
    by_cases h : i < 2^d
    · have a := ih h (by rwa [digit_mod _ h]) test.1
      rwa [digit_mod _ h] at a
    have b : 2^d ≤ i := by omega
    have a := ih (by omega : i-2^d < 2^d)
      (by rwa [digit_div,Nat.add_sub_of_le b]) test.2
    rwa [digit_div,Nat.add_sub_of_le b] at a

theorem valid_bit {k i j : ℕ} {f : ℕ → ℕ} (hi : i < k) (hj : j < 8)
    (h : ∀ t < k, f t ≤ C+top) (ok : f i ≤ top) :
    ((existsSlot (unitVec k) (vec k f) / C) * 255).testBit (j+192*i) = true := by
  let e := fun t => if (C+top-f t).testBit 115 then 1 else 0
  have eq : existsSlot (unitVec k) (vec k f) = vec k (fun t => e t * C) := by
    change Dual.live _ _ = _
    rw [Dual.live_vec h]
    exact vec_ext (fun t _ => single_and _ _)
  have ei : e i = 1 := by
    have bit : (C+top-f i).testBit 115 = true := by
      apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      · change C ≤ _
        omega
      exact (Nat.sub_le _ _).trans_lt (by decide : C+top < 2^(115+1))
    exact if_pos bit
  have be : bounded k (fun t => e t*255) := by
    intro t _
    dsimp only [e]
    split <;> decide
  rw [eq,vecDiv (by decide : 0 < C),vec_mul,← location _ _ (by omega : j < 192),
    vec_digit be hi,ei,one_mul,show (255:ℕ) = 2^8-1 by decide,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

theorem selected_eq (u x m : ℕ) (ps : List ℕ) :
    selected u x m ps =
    (streaks u ((x+7*u) &&& ((2^76-1)*u)) m ps &&& ((existsSlot u x / C)*255)) := rfl

theorem block_ok {k i n z m d : ℕ} {f : ℕ → ℕ} {ps : List ℕ}
    (hi : i < k) (len : k ≤ 2^d) (h : ∀ t < k, f t ≤ C+top) (ok : f i ≤ top)
    (lo : n ≤ f i) (up : f i ≤ n+7) (lz : n ≤ z) (uz : z ≤ n+7) (phase : z%16=8)
    (bounds : ∀ q ∈ ps, 3 ≤ q ∧ q ≤ 3000) (hit : found n z (f i) i m ps)
    (test : block d (unitVec k) (vec k f) m ps = true) : reject n = true := by
  have nz : existsSlot (unitVec k) (vec k f) ≠ 0 := by
    change Dual.live _ _ ≠ 0
    intro e
    have a := Dual.active_slot h hi ok
    simp [e,digit,Dual.cap] at a
  simp only [block,Bool.or_eq_true,Nat.beq_eq,nz,false_or] at test
  let g := fun t => (f t+7)%2^76
  have hy : ∀ t < k, g t < 2^76 := fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  have eq : g i=f i+7 := Nat.mod_eq_of_lt ((Nat.add_le_add_right ok 7).trans_lt
    (by decide : top+7 < 2^76))
  have hj : f i-n < 8 := by omega
  have flag : (digit (selected (unitVec k) (vec k f) m ps) i).testBit (f i-n) = true := by
    rw [location _ _ (by omega : f i-n < 192)]
    rw [selected_eq,Nat.testBit_and,Bool.and_eq_true,Dual.clip76 h]
    exact ⟨visible hi hy eq lo up lz uz phase bounds hit,valid_bit hi hj h ok⟩
  have bd : bounded k f := fun t ht => (h t ht).trans_lt (by decide : C+top < stride)
  have res := descend_ok (hi.trans_le len) hj flag test
  rwa [vec_digit bd hi,show f i-(f i-n)=n by omega] at res

theorem group_ok {k i n z r m d D : ℕ} {f : ℕ → ℕ} {ps : List ℕ}
    (hi : i < k) (len : k ≤ 2^d) (h : ∀ t < k, f t ≤ C) (ok : r ≤ top)
    (lo : n ≤ r) (up : r ≤ n+7) (lz : n ≤ z) (uz : z ≤ n+7) (phase : z%16=8)
    (bounds : ∀ q ∈ ps, 3 ≤ q ∧ q ≤ 3000) (hit : found n z r i m ps)
     (eq : f i = r%D)
    (test : group (unitVec k) D (vec k f) m ps d (top/D+1) = true) : reject n = true := by
  have step (a j : ℕ) (hj : j < a) (pass : group (unitVec k) D (vec k f) m ps d a = true) :
      block d (unitVec k) (vec k f + j*D*unitVec k) m ps = true := by
    induction a with
    | zero => omega
    | succ a ih =>
      rw [group,Bool.and_eq_true] at pass
      by_cases e : j=a
      · subst j; exact pass.1
      exact ih (by omega) pass.2
  have le : r/D ≤ top/D := Nat.div_le_div_right ok
  have pass := step _ (r/D) (by omega) test
  rw [broadcast,vec_add] at pass
  have rr : f i + r/D*D = r := by rw [eq,mul_comm,Nat.mod_add_div]
  exact block_ok hi len (fun t ht => Nat.add_le_add (h t ht) ((Nat.div_mul_le_self r D).trans ok))
    (rr.trans_le ok) (lo.trans_eq rr.symm) (rr.trans_le up) lz uz phase bounds (by rwa [rr]) pass

end Fan
