import FanMarks

namespace Fan
open BatchCube Cubic

theorem flagHit {k i j m : ℕ} {g : ℕ → ℕ} {ps : List ℕ} (hi : i < k)
    (hy : ∀ t < k, g t < 2^76) (bounds : ∀ q ∈ ps, 3 ≤ q ∧ q ≤ 3000)
    (has : m.testBit (j+192*i) = true ∨ ∃ q ∈ ps, g i % q^3 = j) (small : j ≤ 14) :
    (paintAll (unitVec k) (vec k g) ps m).testBit (j+192*i) = true := by
  induction ps generalizing m with
  | nil =>
    simpa [paintAll] using has
  | cons q ps ih =>
    rw [paintAll]
    apply ih (fun r hr => bounds _ (List.mem_cons_of_mem _ hr))
    rcases has with direct|⟨r,hr,e⟩
    · left
      change (m ||| markOne _ _ q).testBit _ = true
      rw [Nat.testBit_or,direct,Bool.true_or]
    rcases List.mem_cons.mp hr with rfl|hr
    · left
      change (m ||| markOne _ _ r).testBit _ = true
      rw [Nat.testBit_or,Bool.or_eq_true]
      right
      obtain ⟨lo,high⟩ := bounds _ (List.mem_cons_self ..)
      rw [← e]
      exact markFlag hi hy lo high (e.trans_le small)
    exact Or.inr ⟨r,hr,e⟩

theorem zHit {k i : ℕ} {g : ℕ → ℕ} (hi : i < k) (hy : ∀ t < k, g t < 2^76) :
    (light (unitVec k) ((vec k g + 8*unitVec k) &&& (15*unitVec k))).testBit
      (((g i+8)%16)+192*i) = true := by
  have h : bounded k (fun i => g i+8) :=
    fun j hj => (Nat.add_le_add_right (hy j hj).le 8).trans_lt (by decide : 2^76+8 < stride)
  have b₁ : bounded k (fun _ => 15) := fun _ _ => by change 15 < stride; decide
  rw [broadcast,broadcast,vec_add,vec_and h b₁]
  have b₂ : bounded k (fun j => (g j+8) &&& 15) :=
    fun _ _ => Nat.and_le_right.trans_lt (by decide : 15 < stride)
  have flag := maskFlag hi b₂
  rwa [show ((g i+8) &&& 15)%16=(g i+8)%16 by
    rw [show (15:ℕ)=2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod _ _] at flag

def found (n z r i m : ℕ) (ps : List ℕ) : Prop :=
  ∀ y, n ≤ y → y ≤ n+7 → y ≠ z →
    m.testBit (r+7-y+192*i) = true ∨ ∃ q ∈ ps, q^3 ∣ y

theorem visible {k i n z r m : ℕ} {g : ℕ → ℕ} {ps : List ℕ}
    (hi : i < k) (hy : ∀ t < k, g t < 2^76) (eq : g i=r+7)
    (lo : n ≤ r) (up : r ≤ n+7) (lz : n ≤ z) (uz : z ≤ n+7) (phase : z%16=8)
    (bounds : ∀ q ∈ ps, 3 ≤ q ∧ q ≤ 3000) (h : found n z r i m ps) :
    (streaks (unitVec k) (vec k g) m ps).testBit (r-n+192*i) = true := by
  let u := unitVec k
  let a := light u ((vec k g + 8*u) &&& (15*u))
  change (streak false (paintAll u (vec k g) ps (a ||| m))).testBit _ = true
  apply full_streak
  intro t lt ht
  let y := r+7+192*i-t
  have l : n ≤ y := by unfold y; omega
  have v : y ≤ n+7 := by unfold y; omega
  have wd : r+7-y ≤ 14 := by omega
  rw [show t=r+7-y+192*i by unfold y; omega]
  refine flagHit hi hy bounds ?_ wd
  by_cases e : y=z
  · left
    rw [Nat.testBit_or,Bool.or_eq_true]
    left
    rw [show r+7-y=(g i+8)%16 by omega]
    exact zHit hi hy
  rcases h y l v e with hm|⟨q,hq,dq⟩
  · left
    rw [Nat.testBit_or,hm,Bool.or_true]
  right
  have bound : 27 ≤ q^3 := Nat.pow_le_pow_left (bounds q hq).1 3
  refine ⟨q,hq,?_⟩
  calc
    _ = (r+7-y+y)%q^3 := by rw [Nat.sub_add_cancel (by omega : y ≤ r+7),eq]
    _ = r+7-y := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dq,add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : r+7-y < q^3)]

end Fan
