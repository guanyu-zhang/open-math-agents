import FanGrid
import DualArithmetic

namespace Fan
open BatchCube BigPair

def select16 (x j : ℕ) : ℕ := if x.testBit j then 65535 else 0

theorem select_vec {k j : ℕ} {f : ℕ → ℕ} (hv : bounded k f) (hj : j < 192) :
    choose (unitVec k) (vec k f) (2^j) = vec k (fun i => select16 (f i) j) := by
  have hb : bounded k (fun _ => 2^j) := by
    intro _ _
    change 2^j < 2^192
    exact Nat.pow_lt_pow_right (by decide) hj
  change ((vec k f &&& (2^j*unitVec k))/2^j)*65535 = _
  rw [broadcast,vec_and hv hb]
  let g := fun i => if (f i).testBit j then 1 else 0
  have eq : vec k (fun i => f i &&& 2^j) = vec k (fun i => g i * 2^j) :=
    vec_ext (fun i _ => single_and _ _)
  rw [eq,vecDiv (Nat.two_pow_pos _),vec_mul]
  apply vec_ext
  intro i hi
  simp [select16,g]

theorem small_select (x j : ℕ) : select16 x j < stride := by
  unfold select16
  split <;> decide

theorem nextSlot (x j : ℕ) (hj : j < 4) :
    let v := 2^(x%2^j)
    v + (v &&& select16 x j)*(2^(2^j)-1) = 2^(x%2^(j+1)) := by
  have h : x%2^j < 16 := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    (show 2^j ≤ 16 from Nat.pow_le_pow_right (by decide) (by omega : j ≤ 4))
  have hlt : 2^(x%2^j) < 2^16 := Nat.pow_lt_pow_right (by decide) h
  dsimp only
  rw [nextDigit,select16]
  split
  · rw [show (65535:ℕ)=2^16-1 by decide,Nat.and_two_pow_sub_one_of_lt_two_pow hlt,
        one_mul,pow_add,Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right (2^(x%2^j)) (Nat.two_pow_pos (2^j))
    omega
  simp

theorem lift_vec {k j : ℕ} {f : ℕ → ℕ} (hv : bounded k f) (hj : j < 4) :
    liftBit (unitVec k) (vec k f) (vec k (fun i => 2^(f i%2^j))) (2^j) =
      vec k (fun i => 2^(f i%2^(j+1))) := by
  have h : bounded k (fun i => 2^(f i%2^j)) := by
    intro i _
    have u := Nat.mod_lt (f i) (Nat.two_pow_pos j)
    have v : 2^j ≤ 16 := Nat.pow_le_pow_right (by decide) (by omega : j ≤ 4)
    change 2^(f i%2^j)<2^192
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hs : bounded k (fun i => select16 (f i) j) := fun _ _ => small_select _ _
  let v := vec k (fun i => 2^(f i%2^j))
  change v + (v &&& choose (unitVec k) (vec k f) (2^j))*(2^(2^j)-1) = _
  unfold v
  rw [select_vec hv (by omega),vec_and h hs,vec_mul,vec_add]
  exact vec_ext (fun _ _ => nextSlot _ _ hj)

set_option maxRecDepth 12000 in
theorem light_vec {k : ℕ} {f : ℕ → ℕ} (hv : bounded k f) :
    light (unitVec k) (vec k f) = vec k (fun i => 2^(f i%16)) := by
  have v0 := lift_vec (j:=0) hv (by decide)
  have v1 := lift_vec (j:=1) hv (by decide)
  have v2 := lift_vec (j:=2) hv (by decide)
  have v3 := lift_vec (j:=3) hv (by decide)
  have eq : vec k (fun i => 2^(f i%2^0)) = unitVec k := by
    rw [vec_unit]
    exact vec_ext (fun _ _ => by simp [Nat.mod_one])
  rw [eq] at v0
  replace v1 := (congrArg (fun p => liftBit (unitVec k) (vec k f) p (2^1)) v0).trans v1
  replace v2 := (congrArg (fun p => liftBit (unitVec k) (vec k f) p (2^2)) v1).trans v2
  have out := (congrArg (fun p => liftBit (unitVec k) (vec k f) p 8) v2).trans v3
  exact out

end Fan
