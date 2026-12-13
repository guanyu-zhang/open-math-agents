import FanGrid
import HighDigits

namespace Fan
open BigPair BatchCube Cubic

def factor (d : ℕ) := F/d + 1
def decode (d x : ℕ) := (x+C-(x*factor d/F)*d)%C

theorem precision {d : ℕ} (hd : 0 < d) : F ≤ d*factor d ∧ d*factor d ≤ F+d := by
  have := Nat.mod_add_div F d
  have := Nat.mod_lt F hd
  unfold factor
  rw [mul_add,mul_one]
  omega

theorem scaled_bound {x d : ℕ} (hd : 0 < d) (hu : d ≤ 2^107) (hx : x ≤ 64*d) :
    x*factor d < 256*F := by
  have h := (Nat.mul_le_mul_right (factor d) hx)
  rw [mul_assoc] at h
  have b := (precision hd).2
  unfold F at *
  omega

theorem noBorrow {x d : ℕ} (hd : 0 < d) (hu : d ≤ 2^107) (hx : x ≤ 64*d) :
    (x*factor d/F)*d ≤ x+C := by
  have w := (Nat.div_lt_iff_lt_mul (by decide : 0 < F)).mpr (scaled_bound hd hu hx)
  exact (Nat.mul_le_mul w.le hu).trans ((by decide : 256*2^107 ≤ C).trans (Nat.le_add_left ..))

/-- Only residues of size at most the endpoint have to be recovered. -/
theorem exact_residue {x d : ℕ} (hd : 0 < d) (hu : d ≤ 2^107) (hx : x ≤ 64*d)
    (small : x%d ≤ top) : decode d x = x%d := by
  let f := factor d
  have pos : 0 < F := by decide
  have pr := precision hd
  have lower : (x/d) ≤ x*f/F := by
    rw [Nat.le_div_iff_mul_le pos]
    calc
      _ ≤ x/d*(d*f) := Nat.mul_le_mul_left _ pr.1
      _ = x/d*d*f := by ring
      _ ≤ x*f := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x d)
  have error : x*d < (d-x%d)*F := by
    have b := Nat.mod_lt x hd
    rcases le_or_gt d (2*top) with h|h
    · have a := (Nat.mul_le_mul (hx.trans (Nat.mul_le_mul_left _ h)) h)
      exact a.trans_lt (lt_of_lt_of_le (by decide : (64*(2*top))*(2*top) < F)
        (Nat.le_mul_of_pos_left _ (by omega)))
    have step : x < F/2 := by unfold F at *; omega
    have t : d ≤ 2*(d-x%d) := by omega
    calc
      _ < F/2*d := Nat.mul_lt_mul_of_pos_right step hd
      _ ≤ F/2*(2*(d-x%d)) := Nat.mul_le_mul_left _ t
      _ = _ := by rw [← mul_assoc,show F/2*2=F by decide,mul_comm]
  have upper : x*f/F < x/d+1 := by
    rw [Nat.div_lt_iff_lt_mul pos]
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    calc
      d*(x*f) = x*(d*f) := by ring
      _ ≤ x*(F+d) := Nat.mul_le_mul_left _ pr.2
      _ = x*F+x*d := by ring
      _ < x*F+(d-x%d)*F := Nat.add_lt_add_left error _
      _ = (x+(d-x%d))*F := by ring
      _ = d*((x/d+1)*F) := by
        rw [show x+(d-x%d)=d*(x/d+1) by
          rw [mul_add,mul_one]
          have := Nat.mod_add_div x d
          have := Nat.mod_lt x hd
          omega,mul_assoc]
  have eq : x*factor d/F = x/d := le_antisymm (Nat.le_of_lt_succ upper) lower
  have hmod : x+C-x/d*d = x%d+C := by
    rw [mul_comm (x/d)]
    have := Nat.mod_add_div x d
    omega
  unfold decode
  rw [eq,hmod,Nat.add_mod_right,Nat.mod_eq_of_lt (small.trans_lt (by decide : top < C))]

theorem cutTop (x : ℕ) : (x &&& (255*F)) = (x/F &&& 255) * F := by
  have p : 0 < F := by decide
  have zero : (x &&& (255*F))%F = 0 := by
    rw [show (x &&& (255*F))%F = (x%F &&& (255*F)%F) from Nat.and_mod_two_pow]
    simp
  have high : (x &&& (255*F))/F = (x/F &&& (255*F)/F) := Nat.and_div_two_pow
  have eq := Nat.mod_add_div (x &&& (255*F)) F
  rw [zero,zero_add,high,Nat.mul_div_cancel _ p,mul_comm] at eq
  exact eq.symm

theorem reduce_vec {k d : ℕ} {f : ℕ → ℕ} (hd : 0 < d) (hu : d ≤ 2^107)
    (hx : ∀ i < k, f i ≤ 64*d) :
    residues (unitVec k) d (vec k f) = vec k (fun i => decode d (f i)) := by
  have hv : bounded k (fun i => f i*factor d) :=
    fun i hi => (scaled_bound hd hu (hx i hi)).trans (by decide : 256*F < stride)
  have hm : bounded k (fun _ => 255*F) := fun _ _ => by change 255*F < stride; decide
  have hs : bounded k (fun i => f i+C-f i*factor d/F*d) := by
    intro i hi
    have := hx i hi
    exact (Nat.sub_le _ _).trans_lt (by unfold C stride; omega)
  have hh : bounded k (fun _ => C-1) := fun _ _ => by change C-1 < stride; decide
  have tri : vec k (fun i => (f i * factor d) &&& (255*F)) =
      vec k (fun i => (f i * factor d/F)*F) := by
    apply vec_ext
    intro i hi
    have lt := (Nat.div_lt_iff_lt_mul (by decide : 0 < F)).mpr (scaled_bound hd hu (hx i hi))
    rw [cutTop,show 255=2^8-1 by decide,Nat.and_two_pow_sub_one_of_lt_two_pow
      (show f i*factor d/F < 2^8 from lt)]
  change ((vec k f + C*unitVec k -
    ((vec k f * factor d &&& (255*F*unitVec k))/F)*d) &&& ((C-1)*unitVec k)) = _
  rw [broadcast,broadcast,broadcast,vec_mul,vec_and hv hm,tri,vecDiv (by decide : 0 < F),
      vec_mul,vec_add,vec_sub (fun i hi => noBorrow hd hu (hx i hi)),vec_and hs hh]
  exact vec_ext (fun i _ => Nat.and_two_pow_sub_one_eq_mod _ 115)

end Fan
