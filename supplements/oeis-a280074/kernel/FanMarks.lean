import FanLight
import DualVotes

namespace Fan
open BatchCube Dual BigPair Cubic

theorem location {s : ℕ} (i x : ℕ) (hs : s < 192) :
    (digit x i).testBit s = x.testBit (s+192*i) := by
  unfold digit stride
  rw [← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    decide_eq_true hs,Bool.true_and]

theorem maskFlag {k i : ℕ} {f : ℕ → ℕ} (hi : i < k) (hv : bounded k f) :
    (light (unitVec k) (vec k f)).testBit ((f i%16)+192*i) = true := by
  have h : bounded k (fun j => 2^(f j%16)) := by
    intro j _
    change 2^(f j%16) < 2^192
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [light_vec hv, ← location _ _ (by omega : f i%16 < 192),vec_digit h hi,Nat.testBit_two_pow_self]

theorem witness {k d i : ℕ} {f : ℕ → ℕ} (hi : i < k)
    (hy : ∀ j < k, f j < 2^76) (hd : 1 < d) (hu : d ≤ 2^35)
    (h : f i % d ≤ 14) :
    let v := vec k (fun j => scaled (f j) d)
    let w := b*2^36
    let u := unitVec k
    (choose u ((w+(15*b-1))*u - v) w).testBit ((f i%d)+192*i) = true := by
  let w := b*2^36
  let g j := w+(15*b-1)-scaled (f j) d
  have hh (j : ℕ) (_ : j < k) : scaled (f j) d ≤ w+(15*b-1) :=
    (scaled_bound (f j) hu).le.trans (by unfold w; decide)
  have bd : bounded k g :=
    fun j _ => (Nat.sub_le _ _).trans_lt (by unfold w; decide)
  have pass : scaled (f i) d < 15*b := by
    rw [← Nat.div_lt_iff_lt_mul (by decide : 0 < b),scaled_eq (hy i hi) hd hu]
    omega
  have active : select16 (g i) 148 = 65535 := by
    unfold select16
    apply if_pos
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    · unfold g w b at *
      omega
    · exact (Nat.sub_le _ _).trans_lt (by unfold w; decide)
  have bounds : bounded k (fun j => select16 (g j) 148) := fun _ _ => small_select _ _
  dsimp only
  rw [broadcast,vec_sub hh,show b*2^36=2^148 by decide,select_vec bd (by decide : 148 < 192)]
  rw [← location _ _ (by omega : f i%d < 192),vec_digit bounds hi,active,
    show (65535:ℕ)=2^16-1 by decide,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

theorem residueLamp {k d i : ℕ} {f : ℕ → ℕ} (hi : i < k)
    (hy : ∀ j < k, f j < 2^76) (hd : 1 < d) (hu : d ≤ 2^35)
    (h : f i % d ≤ 14) :
    (light (unitVec k) ((vec k (fun j => scaled (f j) d) &&& (15*b*unitVec k))/b)).testBit
      ((f i%d)+192*i) = true := by
  let g j := f j%d &&& 15
  have hv : bounded k (fun j => scaled (f j) d) :=
    fun j _ => (scaled_bound _ hu).trans (by decide : b*2^35 < stride)
  have w : bounded k (fun _ => 15*b) := fun _ _ => by change 15*b < stride; decide
  have h1 : vec k (fun j => scaled (f j) d &&& (15*b)) = vec k (fun j => g j*b) := by
    apply vec_ext
    intro j hj
    rw [Dual.cut_high,scaled_eq (hy j hj) hd hu]
  have bg : bounded k g := fun _ _ => Nat.and_le_right.trans_lt (by decide : 15 < stride)
  have eq : g i%16=f i%d := by
    unfold g
    rw [show (15:ℕ)=2^4-1 by decide,Nat.and_two_pow_sub_one_of_lt_two_pow
      (by omega : f i%d < 2^4),Nat.mod_eq_of_lt (by omega : f i%d < 16)]
  rw [broadcast,vec_and hv w,h1,vecDiv (by decide : 0 < b)]
  exact eq ▸ maskFlag hi bg

theorem markFlag {k q i : ℕ} {f : ℕ → ℕ} (hi : i < k)
    (hy : ∀ j < k, f j < 2^76) (lo : 3 ≤ q) (hu : q ≤ 3000) (h : f i % q^3 ≤ 14) :
    (markOne (unitVec k) (vec k f) q).testBit ((f i%q^3)+192*i) = true := by
  have hd : 1 < q^3 := lt_of_lt_of_le (by decide : 1 < 3^3) (Nat.pow_le_pow_left lo _)
  have ht : q^3 ≤ 2^35 := (Nat.pow_le_pow_left hu _).trans (by decide)
  let v := (vec k f*(b/q^3+1) &&& ((b-1)*unitVec k))*q^3
  let w := b*2^36
  let u := unitVec k
  change (choose u ((w+(15*b-1))*u - v) w &&& light u ((v &&& (15*b*u))/b)).testBit _ = true
  unfold v
  rw [Nat.testBit_and,scaled_vec hy,Bool.and_eq_true]
  exact ⟨witness hi hy hd ht h,residueLamp hi hy hd ht h⟩

end Fan
