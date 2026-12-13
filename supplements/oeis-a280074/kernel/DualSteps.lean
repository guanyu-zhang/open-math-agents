import DualVotes

namespace Dual
open BigPair Cubic BatchCube

theorem stepPass {k i : ℕ} {f w : ℕ → ℕ} {ps : List ℕ} {n t : ℕ}
    (hi : i < k) (len : k ≤ 8192) (low : ∀ p ∈ ps, 3 ≤ p) (size : ps.length ≤ 8192)
    (h : ∀ j < k, f j + w j*n ≤ cap)
    (test : eachStep (unitVec k) (vec k w) ps n (vec k f) = true)
    (lt : t < n) (ok : f i + w i*t ≤ top) :
    localCheck true ps (f i+w i*t+7) 128 = true := by
  induction n generalizing t f with
  | zero => omega
  | succ n ih =>
    have h' : ∀ j < k, f j ≤ cap+top := fun j hj => by have := h j hj; omega
    have ub : f i ≤ top := by omega
    have nz : live (unitVec k) (vec k f) ≠ 0 := by
      intro e
      have H := active_slot h' hi ub
      simp [e,digit,cap] at H
    simp only [eachStep,Bool.or_eq_true,Nat.beq_eq,nz,false_or,Bool.and_eq_true] at test
    cases t with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero]
      exact checkOne h' hi ub len low size test.1
    | succ t =>
      have H (j : ℕ) : f j + w j*(t+1) = w j + f j + w j*t := by ring
      rw [H] at ok ⊢
      have next := test.2
      change eachStep _ _ _ n (vec k w + vec k f) = true at next
      rw [vec_add] at next
      refine ih ?_ next (by omega) ok
      intro j hj
      have t := h j hj
      rw [mul_add,mul_one] at t
      omega

theorem level {k Q i : ℕ} {f g : ℕ → ℕ} {ps : List ℕ} {j n : ℕ}
    (hi : i < k) (len : k ≤ 8192) (low : ∀ p ∈ ps, 3 ≤ p) (size : ps.length ≤ 8192)
    (hf : ∀ t < k, f t < 2^21) (hg : ∀ t < k, g t < cut)
    (lo : 1 < Q) (hu : Q ≤ 2^35)
    (test : around (unitVec k) (vec k f) (vec k g) Q (vec k (fun t => f t^3*Q)) ps n = true)
    (lj : 1 ≤ j) (hj : j ≤ n) (sn : n ≤ 7) :
    ∀ a t, a = g i*j%Q ∨ a = Q-g i*j%Q → t < 22 →
      f i^3*a + f i^3*Q*t ≤ top →
      localCheck true ps (f i^3*a+f i^3*Q*t+7) 128 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [around] at test
    simp only [Bool.and_eq_true] at test
    by_cases eq : j=n+1
    · subst j
      intro a t ha lt topok
      have gs : ∀ m < k, g m * (n+1) < 2^76 :=
        fun m hm => (Nat.mul_le_mul (hg m hm).le sn).trans_lt (by decide : cut*7 < 2^76)
      let r m := g m*(n+1)%Q
      have le (m : ℕ) : r m ≤ Q := (Nat.mod_lt _ (by omega : 0 < Q)).le
      have gm : ∀ m < k, r m < cut :=
        fun m _ => ((le m).trans hu).trans_lt (by decide : 2^35 < cut)
      have he : product (unitVec k) (vec k f) (modulo (unitVec k) (vec k g * (n+1)) Q) =
          vec k (fun m => f m^3 * r m) := by
        rw [vec_mul,modulo_vec gs lo hu]
        exact triple hf gm
      let w m := f m^3*Q
      let x m := f m^3*r m
      have v (m : ℕ) (_ : m < k) : x m ≤ w m := Nat.mul_le_mul_left _ (le m)
      have h (m : ℕ) (hm : m < k) : w m*23 ≤ cap := by
        have u := Nat.mul_le_mul (Nat.pow_le_pow_left (hf _ hm).le 3) hu
        exact (Nat.mul_le_mul_right _ u).trans (by decide : ((2^21)^3*2^35)*23 ≤ cap)
      have pair := test.1
      change eachStep _ _ _ 22 (product _ _ (modulo _ (vec k g * (n+1)) Q)) = true ∧
        eachStep _ _ _ 22 (vec k w - product _ _ (modulo _ (vec k g * (n+1)) Q)) = true at pair
      rw [he,vec_sub v] at pair
      rcases ha with rfl|rfl
      · exact stepPass (f:=x) (w:=w) hi len low size
          (fun m hm => by have := h m hm; have := v m hm; omega) pair.1 lt topok
      rw [Nat.mul_sub] at topok ⊢
      exact stepPass (f:=fun m => w m - x m) (w:=w) hi len low size
        (fun m hm => by have := h m hm; omega) pair.2 lt topok
    exact ih test.2 (by omega) (by omega)

end Dual
