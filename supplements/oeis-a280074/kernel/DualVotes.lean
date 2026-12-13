import DualArithmetic
import NearProof

namespace Dual
open BatchCube BigPair Cubic

theorem live_vec {k : ℕ} {f : ℕ → ℕ} (h : ∀ i < k, f i ≤ cap + top) :
    live (unitVec k) (vec k f) = vec k (fun i => (cap+top-f i) &&& cap) := by
  have v : bounded k (fun i => cap+top-f i) :=
    fun i _ => (Nat.sub_le _ _).trans_lt (by decide : cap+top < stride)
  have t : bounded k (fun _ => cap) := fun _ _ => by change cap < stride; decide
  change (((cap+top)*unitVec k - vec k f) &&& (cap*unitVec k)) = _
  rw [broadcast,broadcast,vec_sub h,vec_and v t]

theorem active_slot {k i : ℕ} {f : ℕ → ℕ} (h : ∀ i < k, f i ≤ cap+top)
    (hi : i < k) (ok : f i ≤ top) :
    digit (live (unitVec k) (vec k f)) i = cap := by
  have bound : bounded k (fun i => (cap+top-f i) &&& cap) :=
    fun _ _ => Nat.and_le_right.trans_lt (by decide : cap < stride)
  rw [live_vec h, vec_digit bound hi]
  apply highBit (i:=115)
  · unfold cap; omega
  exact (Nat.sub_le _ _).trans_lt (by decide : cap+top < 2^(115+1))

theorem clip76 {k : ℕ} {f : ℕ → ℕ} (h : ∀ i < k, f i ≤ cap+top) :
    (vec k f + 7*unitVec k) &&& (((2:ℕ)^76-1)*unitVec k) =
      vec k (fun i => (f i+7)%2^76) := by
  have hv : bounded k (fun i => f i+7) :=
    fun i hi => Nat.add_le_add_right (h i hi) 7 |>.trans_lt (by decide : cap+top+7 < stride)
  have hm : bounded k (fun _ => (2:ℕ)^76-1) :=
    fun _ _ => by change (2:ℕ)^76-1 < stride; decide
  rw [broadcast,broadcast,vec_add,vec_and hv hm]
  exact vec_ext (fun i _ => Nat.and_two_pow_sub_one_eq_mod _ 76)

theorem checkOne {k i : ℕ} {f : ℕ → ℕ} {ps : List ℕ}
    (h : ∀ j < k, f j ≤ cap+top) (hi : i < k) (ok : f i ≤ top) (len : k ≤ 8192)
    (low : ∀ p ∈ ps, 3 ≤ p) (size : ps.length ≤ 8192)
    (test : tally (unitVec k) (vec k f) (live (unitVec k) (vec k f)) ps = true) :
    localCheck true ps (f i+7) 128 = true := by
  let g := fun j => (f j+7)%2^76
  have hg : ∀ j < k, g j < err :=
    fun _ _ => (Nat.mod_lt _ (by decide : 0 < 2^76)).trans (by decide : 2^76 < err)
  have eq : g i = f i+7 := Nat.mod_eq_of_lt ((Nat.add_le_add_right ok 7).trans_lt
    (by decide : top+7 < 2^76))
  rcases lt_or_ge (score (g i) ps) (5*b) with a|a
  · rw [← eq]
    exact quick (hg i hi) low a
  have hit := Near.vote_hit hi hg low size a
  let v := Near.votes (unitVec k) (vec k g) ps
  have flag : digit (v &&& (1024 * live (unitVec k) (vec k f))) i ≠ 0 := by
    let r := fun j => (cap+top-f j) &&& cap
    have bk : bounded k (fun j => r j*1024) :=
      fun j _ => (Nat.mul_le_mul_right 1024 (show r j ≤ cap from Nat.and_le_right)).trans_lt
        (by decide : cap*1024 < stride)
    have high := highBit (x:=cap+top-f i) (i:=115) (by change cap ≤ cap+top-f i; omega)
      ((Nat.sub_le _ _).trans_lt (by decide : cap+top < 2^(115+1)))
    have mask (x : ℕ) : digit (x &&& (8192*b*unitVec k)) i &&& (cap*1024) =
        digit (x &&& (8192*b*unitVec k)) i := by
      have bd : bounded k (fun _ => 8192*b) :=
        fun _ _ => by change 8192*b < stride; decide
      rw [broadcast,arbitrary_and _ bd,vec_digit
        (fun _ _ => Nat.and_le_right.trans_lt (by decide : 8192*b < stride)) hi]
      rw [show cap*1024=8192*b by decide,Nat.and_assoc,Nat.and_self]
    rw [live_vec h,mul_comm 1024,vec_mul,arbitrary_and v bk,vec_digit
      (fun j hj => Nat.and_le_right.trans_lt (bk j hj)) hi]
    rw [show r i=cap from high]
    change digit (v) i &&& (cap*1024) ≠ 0
    change digit ((8187*b*unitVec k+total (unitVec k) (vec k g) ps) &&&
      (8192*b*unitVec k)) i &&& (cap*1024) ≠ 0
    rw [mask]
    exact hit
  change Near.review ps 13 (Near.votes (unitVec k)
      ((vec k f + 7*unitVec k) &&& (((2:ℕ)^76-1)*unitVec k)) ps &&&
      (1024 * live (unitVec k) (vec k f)))
      ((vec k f + 7*unitVec k) &&& (((2:ℕ)^76-1)*unitVec k)) = true at test
  rw [clip76 h] at test
  have key := Near.review_ok (show i < 2^13 from hi.trans_le len) flag test
  have bd : bounded k g := fun j hj => (hg j hj).trans (by decide : err < stride)
  change localCheck true ps (digit (vec k g) i) 128 = true at key
  rwa [vec_digit bd hi,eq] at key

end Dual
