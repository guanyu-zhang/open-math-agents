import VectorCheck
import ThreeMasks
import Mathlib.Tactic.Linarith

namespace BatchCube

def vec : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0 + stride * vec n (fun i => f (i+1))

theorem vec_add (k : ℕ) (f g : ℕ → ℕ) :
    vec k f + vec k g = vec k (fun i => f i + g i) := by
  induction k generalizing f g with
  | zero => simp [vec]
  | succ n ih =>
    rw [vec,vec,vec,← ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem vec_mul (k t : ℕ) (f : ℕ → ℕ) :
    vec k f * t = vec k (fun i => f i*t) := by
  induction k generalizing f with
  | zero => simp [vec]
  | succ n ih =>
    rw [vec,vec,← ih (fun i => f (i+1))]
    ring

theorem vec_ext {k : ℕ} {f g : ℕ → ℕ} (h : ∀ i < k, f i = g i) :
    vec k f = vec k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [vec,vec,h 0 (by omega),ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => h _ (by omega))]

theorem vec_sub {k : ℕ} {f g : ℕ → ℕ} (h : ∀ i < k, g i ≤ f i) :
    vec k f - vec k g = vec k (fun i => f i - g i) := by
  have eq : vec k (fun i => f i - g i) + vec k g = vec k f := by
    rw [vec_add]
    exact vec_ext (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

theorem vec_zero (k : ℕ) : vec k (fun _ => 0) = 0 := by
  induction k <;> simp_all [vec]

theorem vec_unit (k : ℕ) : unitVec k = vec k (fun _ => 1) := by
  have hs : 0 < stride - 1 := by decide
  have eq : stride^k = vec k (fun _ => 1) * (stride-1) + 1 := by
    induction k with
    | zero => simp [vec]
    | succ n ih =>
      rw [pow_succ,ih,vec]
      have atLeast : 1 ≤ stride := by decide
      rw [mul_comm _ stride]
      calc
        _ = stride * vec n (fun _ => 1) * (stride-1) + stride := by ring
        _ = _ := by rw [add_mul,one_mul]; omega
  change (stride^k-1)/(stride-1) = _
  rw [eq,Nat.add_sub_cancel,Nat.mul_div_cancel _ hs]

theorem broadcast (k c : ℕ) : c * unitVec k = vec k (fun _ => c) := by
  rw [mul_comm,vec_unit,vec_mul]
  simp

def bounded (k : ℕ) (f : ℕ → ℕ) := ∀ i < k, f i < stride

theorem subBound {k : ℕ} {f : ℕ → ℕ} (h : bounded (k+1) f) :
    bounded k (fun i => f (i+1)) :=
  fun i hi => h _ (by omega)

theorem first {k : ℕ} {f : ℕ → ℕ} (h : bounded (k+1) f) :
    vec (k+1) f % stride = f 0 := by
  rw [vec,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega))]

theorem rest {k : ℕ} {f : ℕ → ℕ} (h : bounded (k+1) f) :
    vec (k+1) f / stride = vec k (fun i => f (i+1)) := by
  rw [vec,Nat.add_mul_div_left _ _ (by decide : 0 < stride), Nat.div_eq_of_lt (h 0 (by omega)),
      zero_add]

theorem vec_and {k : ℕ} {f g : ℕ → ℕ} (hf : bounded k f) (hg : bounded k g) :
    vec k f &&& vec k g = vec k (fun i => f i &&& g i) := by
  induction k generalizing f g with
  | zero => simp [vec]
  | succ n ih =>
    have m (x y : ℕ) : (x &&& y) % stride = (x % stride &&& y % stride) := Nat.and_mod_two_pow
    have d (x y : ℕ) : (x &&& y) / stride = (x / stride &&& y / stride) := Nat.and_div_two_pow
    rw [← Nat.mod_add_div (vec (n+1) f &&& vec (n+1) g) stride]
    rw [m,d,first hf,first hg,rest hf,rest hg,
      ih (subBound hf) (subBound hg),vec]

def digit (v i : ℕ) := v / stride^i % stride

theorem vec_digit {k i : ℕ} {f : ℕ → ℕ} (h : bounded k f) (hi : i < k) :
    digit (vec k f) i = f i := by
  induction i generalizing k f with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simpa [digit] using first h
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      unfold digit
      rw [pow_succ',← Nat.div_div_eq_div_mul,rest h]
      exact ih (subBound h) (by omega)

theorem digit_mod {i k : ℕ} (v : ℕ) (h : i < k) :
    digit (v % stride^k) i = digit v i := by
  have dvd : stride^i * stride ∣ stride^k := by
    rw [← pow_succ]
    exact pow_dvd_pow _ h
  unfold digit
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd, Nat.mod_mul_right_div_self]

theorem digit_div {i k : ℕ} (v : ℕ) :
    digit (v / stride^k) i = digit v (k+i) := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_add]

theorem inspect_ok {d i v y : ℕ} (le : i < 2^d) (flag : digit v i ≠ 0)
    (test : inspect d v y = true) : Cubic.localCheck true Cubic.small (digit y i) 128 = true := by
  have nv : v ≠ 0 := fun h => flag (by simp [h,digit])
  induction d generalizing i v y with
  | zero =>
    have hi : i = 0 := by simp at le; omega
    simp only [inspect,Bool.or_eq_true,Nat.beq_eq,nv,false_or] at test
    rw [hi,digit,pow_zero,Nat.div_one]
    exact test
  | succ d ih =>
    simp only [inspect,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true,nv,false_or] at test
    change inspect d (v % stride^(2^d)) (y % stride^(2^d)) = true ∧
      inspect d (v / stride^(2^d)) (y / stride^(2^d)) = true at test
    rw [pow_succ] at le
    by_cases h : i < 2^d
    · have hh : digit (v % stride^(2^d)) i ≠ 0 := (digit_mod _ h).symm ▸ flag
      have a := ih h hh test.1 (fun r => hh (by simp [r,digit]))
      rwa [digit_mod _ h] at a
    have hh : digit (v / stride^(2^d)) (i-2^d) ≠ 0 := by
      rw [digit_div, Nat.add_sub_of_le (by omega : 2^d ≤ i)]
      exact flag
    have a := ih (by omega : i-2^d < 2^d) hh test.2 (fun r => hh (by simp [r,digit]))
    rwa [digit_div,Nat.add_sub_of_le (by omega : 2^d ≤ i)] at a

end BatchCube
