import HighCheck
import VectorDigits

namespace BigPair
open BatchCube

theorem vecDiv {k d : ℕ} {f : ℕ → ℕ} (p : 0 < d) :
    vec k (fun i => f i*d) / d = vec k f := by
  rw [← vec_mul, Nat.mul_div_cancel _ p]

theorem arbitrary_and {k : ℕ} {g : ℕ → ℕ} (x : ℕ) (hg : bounded k g) :
    x &&& vec k g = vec k (fun i => digit x i &&& g i) := by
  induction k generalizing x g with
  | zero => simp [vec]
  | succ n ih =>
    have m (a c : ℕ) : (a &&& c) % stride = (a % stride &&& c % stride) := Nat.and_mod_two_pow
    have d (a c : ℕ) : (a &&& c) / stride = (a / stride &&& c / stride) := Nat.and_div_two_pow
    rw [← Nat.mod_add_div (x &&& vec (n+1) g) stride]
    rw [m,d,first hg,rest hg,ih _ (subBound hg),vec]
    have eq (i : ℕ) : digit (x/stride) i = digit x (i+1) := by
      simpa [Nat.add_comm] using (digit_div (i:=i) (k:=1) x)
    simp only [eq]
    simp only [digit,pow_zero,Nat.div_one]

theorem clip (x k : ℕ) :
    x &&& ((cut-1)*unitVec k) = vec k (fun i => digit x i % cut) := by
  have bd : bounded k (fun _ => cut-1) := by intro i _; change cut-1 < stride; decide
  rw [broadcast,arbitrary_and x bd]
  exact vec_ext (fun i _ => Nat.and_two_pow_sub_one_eq_mod _ 64)

theorem single_and (x j : ℕ) :
    x &&& 2^j = (if x.testBit j then 1 else 0)*2^j := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i=j
  · subst i
    cases h : x.testBit j <;> simp [Nat.testBit_and,h]
  cases h : x.testBit j <;> simp [Nat.testBit_and,Ne.symm e]

def selector (x j : ℕ) := if x.testBit j then stride-1 else 0

theorem plane_eq {k j : ℕ} {f : ℕ → ℕ} (hf : bounded k f) (hl : j < 21) :
    plane (unitVec k) (vec k f) j = vec k (fun i => selector (f i) j) := by
  have hb : bounded k (fun _ => 2^j) := by
    intro i _
    change 2^j < 2^192
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  change ((vec k f &&& (2^j*unitVec k))/2^j)*(stride-1) = _
  rw [broadcast,vec_and hf hb]
  let g := fun i => if (f i).testBit j then 1 else 0
  have eq : vec k (fun i => f i &&& 2^j) = vec k (fun i => g i * 2^j) :=
    vec_ext (fun i _ => single_and _ _)
  rw [eq,vecDiv (Nat.two_pow_pos _),vec_mul]
  apply vec_ext
  intro i hi
  simp [selector,g]

theorem select_eq {v : ℕ} (hv : v < stride) (p j : ℕ) :
    selector p j &&& v = v * (if p.testBit j then 1 else 0) := by
  rw [Nat.and_comm]
  unfold selector
  split
  · exact (Nat.and_two_pow_sub_one_of_lt_two_pow hv).trans (Nat.mul_one _).symm
  simp

theorem nextDigit (p j : ℕ) :
    p % 2^(j+1) = p % 2^j + (if p.testBit j then 1 else 0)*2^j := by
  rw [pow_succ,Nat.mod_mul,mul_comm (2^j),Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (p/2^j) with h|h <;> simp [h]

theorem mul_eq {k t : ℕ} {f g : ℕ → ℕ} (hf : bounded k f) (hg : bounded k g) (ht : t ≤ 21) :
    multiply (unitVec k) (vec k f) (vec k g) t =
      vec k (fun i => g i * (f i % 2^t)) := by
  induction t with
  | zero => simp [multiply,Nat.mod_one,vec_zero]
  | succ j ih =>
    have bd : bounded k (fun i => selector (f i) j) := by
      intro i _
      change selector (f i) j < stride
      unfold selector
      split <;> decide
    change multiply _ _ _ j + (plane _ _ j &&& vec k g)*2^j = _
    rw [ih (by omega),plane_eq hf ht,vec_and bd hg,vec_mul,vec_add]
    apply vec_ext
    intro i hi
    rw [select_eq (hg i hi),nextDigit]
    ring

theorem times {k : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < k, f i < 2^21)
    (hg : bounded k g) :
    multiply (unitVec k) (vec k f) (vec k g) 21 = vec k (fun i => g i * f i) := by
  have bd : bounded k f := fun i hi => (hf i hi).trans (by decide : 2^21 < stride)
  rw [mul_eq bd hg le_rfl]
  exact vec_ext (fun i hi => by rw [Nat.mod_eq_of_lt (hf i hi)])

theorem triple {k : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < k, f i < 2^21)
    (hg : ∀ i < k, g i < cut) :
    product (unitVec k) (vec k f) (vec k g) = vec k (fun i => (f i)^3*g i) := by
  have hg0 : bounded k g := fun i hi => (hg i hi).trans (by decide : cut < stride)
  have hg1 : bounded k (fun i => g i * f i) :=
    fun i hi => (Nat.mul_le_mul (hg i hi).le (hf i hi).le).trans_lt
      (by decide : cut*2^21 < stride)
  have hg2 : bounded k (fun i => g i * f i * f i) :=
    fun i hi => (Nat.mul_le_mul (Nat.mul_le_mul (hg i hi).le (hf i hi).le) (hf i hi).le).trans_lt
      (by decide : cut*2^21*2^21 < stride)
  unfold product
  rw [times hf hg0,times hf hg1,times hf hg2]
  exact vec_ext (fun i _ => by ring)

end BigPair
