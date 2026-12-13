import DualGrid
import HighDigits
import VectorArithmetic

namespace Dual
open BatchCube BigPair

def scaled (y d : ℕ) : ℕ := (y * (b/d+1) % b)*d

theorem scaled_eq {y d : ℕ} (hy : y < 2^76) (hd : 1 < d) (hu : d ≤ 2^35) :
    scaled y d / b = y % d := by
  let r := y%d
  let e := y*(d-b%d)
  have pos : 0 < d := by omega
  have p : 0 < b := by decide
  have error : e < b := by
    exact (Nat.mul_le_mul hy.le ((Nat.sub_le _ _).trans hu)).trans_lt
      (by decide : 2^76*2^35 < b)
  have lo : (r+1)*b ≤ d*b := Nat.mul_le_mul_right _ (Nat.mod_lt y pos)
  have lt : r*b + e < d*b := by rw [add_mul,one_mul] at lo; omega
  have eq : d*(b/d+1) = b+(d-b%d) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div b d
    have := Nat.mod_lt b pos
    omega
  have split : d * (y * (b/d+1)) = r*b+e+d*b*(y/d) := by
    calc
      _ = y*(b+(d-b%d)) := by rw [mul_left_comm,eq]
      _ = (r+d*(y/d))*b+e := by rw [show r+d*(y/d)=y from Nat.mod_add_div y d]; unfold e; ring
      _ = _ := by ring
  unfold scaled
  rw [mul_comm _ d,← Nat.mul_mod_mul_left,split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  rw [add_comm,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt error,zero_add]

theorem cut_high (x m : ℕ) :
    (x &&& (m*b)) = (x/b &&& m) * b := by
  have p : 0 < b := by decide
  have zero : (x &&& (m*b))%b = 0 := by
    rw [show (x &&& (m*b))%b = (x%b &&& (m*b)%b) from Nat.and_mod_two_pow]
    simp
  have high : (x &&& (m*b))/b = (x/b &&& (m*b)/b) := Nat.and_div_two_pow
  have eq := Nat.mod_add_div (x &&& (m*b)) b
  rw [zero,zero_add,high,Nat.mul_div_cancel _ p,mul_comm] at eq
  exact eq.symm

theorem scaled_vec {k d : ℕ} {f : ℕ → ℕ} (hy : ∀ i < k, f i < 2^76) :
    ((vec k f * (b/d+1) &&& ((b-1)*unitVec k))*d) =
      vec k (fun i => scaled (f i) d) := by
  have v : bounded k (fun i => f i * (b/d+1)) := by
    intro i hi
    have t := Nat.mul_le_mul (hy i hi).le (Nat.succ_le_succ (Nat.div_le_self b d))
    exact t.trans_lt (by decide : 2^76*(b+1) < stride)
  have w : bounded k (fun _ => b-1) := fun _ _ => by change b-1 < stride; decide
  rw [broadcast,vec_mul,vec_and v w,vec_mul]
  apply vec_ext
  intro i _
  rw [show f i * (b/d+1) &&& (b-1) = f i * (b/d+1)%b from Nat.and_two_pow_sub_one_eq_mod _ 112]
  rfl

theorem scaled_bound (y : ℕ) {d : ℕ} (hu : d ≤ 2^35) : scaled y d < b*2^35 :=
  (Nat.mul_le_mul (Nat.le_of_lt_succ (show y * (b/d+1) % b < b-1+1 by have := Nat.mod_lt (y * (b/d+1)) (by decide : 0 < b); unfold b at *; omega)) hu).trans_lt (by decide : (b-1)*2^35 < b*2^35)

theorem modulo_vec {k d : ℕ} {f : ℕ → ℕ} (hy : ∀ i < k, f i < 2^76)
    (hd : 1 < d) (hu : d ≤ 2^35) :
    modulo (unitVec k) (vec k f) d = vec k (fun i => f i%d) := by
  have hv : bounded k (fun i => scaled (f i) d) :=
    fun i _ => (scaled_bound _ hu).trans (by decide : b*2^35 < stride)
  have w : bounded k (fun _ => (cut-1)*b) :=
    fun _ _ => by change (cut-1)*b < stride; decide
  change ((vec k f * (b/d+1) &&& ((b-1)*unitVec k))*d &&& ((cut-1)*b*unitVec k))/b = _
  rw [scaled_vec hy,broadcast,vec_and hv w]
  rw [show vec k (fun i => scaled (f i) d &&& ((cut-1)*b)) =
    vec k (fun i => (f i%d)*b) by
      apply vec_ext
      intro i hi
      rw [cut_high,scaled_eq (hy i hi) hd hu]
      have lt := (Nat.mod_lt (f i) (by omega : 0 < d)).trans_le hu
      rw [cut,Nat.and_two_pow_sub_one_of_lt_two_pow (lt.trans (by decide : 2^35 < 2^64))]]
  exact vecDiv (by decide)

end Dual
