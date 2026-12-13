import HighDigits
import VectorArithmetic
import ThreePair

namespace BigPair

open BatchCube Cubic

theorem residue_le {x s d t : ℕ} (l : t*s ≤ x) (h : x ≤ t*s+d) : x%s ≤ d := by
  rw [show x=t*s+(x-t*s) by omega, add_comm (t*s), Nat.add_mul_mod_self_right]
  exact (Nat.mod_le _ _).trans (by omega)

theorem close_residue {x Q g L d : ℕ} (p : 0 < Q)
    (eq : g=scale/Q) (err : x+Q+L*g ≤ d) (bad : x%Q ≤ L ∨ Q ≤ x%Q + L) :
    (x*g+d)%scale ≤ 2*d := by
  let t := x/Q
  let r := x%Q
  let b := scale%Q
  have he : b+Q*g = scale := by rw [eq]; exact Nat.mod_add_div _ _
  have hl : r+Q*t=x := Nat.mod_add_div _ _
  have hb : b ≤ Q := (Nat.mod_lt _ p).le
  have small : t*b ≤ x := by
    have l := Nat.mul_le_mul_left t hb
    rw [Nat.mul_comm t Q] at l
    omega
  have idn : x*g + t*b = t*scale + r*g := by
    calc
      _ = (r+Q*t)*g + t*b := by rw [hl]
      _ = t*(b+Q*g) + r*g := by ring
      _ = _ := by rw [he]
  rcases bad with h|h
  · have h1 : r*g ≤ L*g := Nat.mul_le_mul_right _ h
    apply residue_le (t:=t) <;> omega
  have hi : r*g ≤ Q*g := Nat.mul_le_mul_right _ (Nat.mod_lt _ p).le
  have h1 : Q*g ≤ r*g+L*g := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ h
  apply residue_le (t:=t+1) <;> rw [add_mul,one_mul] <;> omega

def tag (Q d a : ℕ) :=
  if scale ≤ scale+2*d - (a*(420*(scale/Q))+d)%scale then 1 else 0

theorem tag_le (Q d a : ℕ) : tag Q d a ≤ 1 := by unfold tag; split <;> omega

theorem tag_ok {a Q h lim : ℕ} (ha : a < cut) (hq : Q < cut) (p : 0 < Q)
    (le : lim ≤ top/h^3) (good : tag Q (margin h Q) a = 0) :
    interior Q a lim := by
  have e : a*420 + Q + 420*lim*(scale/Q) ≤ margin h Q := by
    have h' := Nat.mul_le_mul_right (scale/Q) (Nat.mul_le_mul_left 420 le)
    change _ ≤ 421*cut + 420*(top/h^3)*(scale/Q)
    omega
  by_contra bad
  unfold interior at bad
  have w := close_residue p rfl e (by omega)
  rw [mul_assoc] at w
  unfold tag at good
  split at good <;> omega

theorem one_bit {x : ℕ} (le : x < 2*scale) :
    x &&& scale = (if scale ≤ x then 1 else 0)*scale := by
  change x &&& 2^118 = _
  rw [single_and]
  by_cases b : scale ≤ x
  · have h : x.testBit 118 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt b le
    rw [if_pos h,if_pos b]
    rfl
  have h : x.testBit 118 = false := Nat.testBit_lt_two_pow (lt_of_not_ge b)
  rw [if_neg b,if_neg (by simp [h]),zero_mul,zero_mul]

theorem tag_vec {k Q d : ℕ} {v : ℕ → ℕ} (hv : ∀ i < k, v i < cut)
    (hd : 2*d < scale) :
    mark (unitVec k) (vec k v) Q d = vec k (fun i => tag Q d (v i)) := by
  let t := 420*(scale/Q)
  have ht : t ≤ 420*scale := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have bd : bounded k (fun i => v i*t+d) := by
    intro i hi
    have hm := Nat.mul_le_mul (hv i hi).le ht
    change v i*t+d < stride
    unfold stride cut scale at *
    omega
  have bm : bounded k (fun _ => scale-1) := by intro i _; change scale-1 < stride; decide
  have bs : bounded k (fun _ => scale) := by intro i _; change scale < stride; decide
  change (((scale+2*d)*unitVec k -
    ((vec k v*t+d*unitVec k) &&& ((scale-1)*unitVec k))) &&& (scale*unitVec k))/scale = _
  rw [broadcast,broadcast,broadcast,broadcast,vec_mul,vec_add,vec_and bd bm]
  have lm : ∀ i < k, (v i*t+d) &&& (scale-1) ≤ scale+2*d :=
    fun _ _ => Nat.and_le_right.trans (by omega)
  have bl : bounded k (fun i => scale+2*d-((v i*t+d) &&& (scale-1))) := by
    intro i _
    apply lt_of_le_of_lt (Nat.sub_le _ _)
    unfold stride scale at *
    omega
  rw [vec_sub lm,vec_and bl bs]
  have e : vec k (fun i => (scale+2*d-((v i*t+d) &&& (scale-1))) &&& scale) =
      vec k (fun i => tag Q d (v i)*scale) := by
    apply vec_ext
    intro i _
    rw [one_bit (by omega),show (v i*t+d) &&& (scale-1) = (v i*t+d)%scale from
      Nat.and_two_pow_sub_one_eq_mod _ 118]
    rfl
  rw [e, vecDiv (by decide : 0 < scale)]

end BigPair
