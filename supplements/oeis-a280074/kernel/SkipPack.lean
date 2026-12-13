import SkipD
import Lean.Elab.Term

namespace SkipD

def span (d : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul d (Nat.add d 1)) (Nat.mul (Nat.add d 2) (Nat.add d 3)))
    (Nat.mul (Nat.mul (Nat.add d 4) (Nat.add d 5)) (Nat.mul (Nat.add d 6) (Nat.add d 7))))
  (Nat.mul (Nat.mul (Nat.mul (Nat.add d 8) (Nat.add d 9)) (Nat.mul (Nat.add d 10) (Nat.add d 11)))
    (Nat.mul (Nat.mul (Nat.add d 12) (Nat.add d 13)) (Nat.mul (Nat.add d 14) (Nat.add d 15))))

theorem in_span {d v : ℕ} (l : d ≤ v) (u : v < d+16) : v ∣ span d := by
  have eq : span d = d.ascFactorialBinary 16 := by
    rw [← Nat.ascFactorial_eq_ascFactorialBinary]
    change d*(d+1)*((d+2)*(d+3))*( (d+4)*(d+5)*((d+6)*(d+7)))*
      ((d+8)*(d+9)*((d+10)*(d+11))*((d+12)*(d+13)*((d+14)*(d+15)))) =
      d.ascFactorial 16
    simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero,mul_one,Nat.add_zero]
    ac_rfl
  exact eq.symm ▸ factor l u

def wide : ℕ → ℕ → ℕ
  | 0,d => span d
  | k+1,d => Nat.mul (wide k d) (wide k (Nat.add d (Nat.pow 2 (Nat.add k 4))))

theorem in_wide {d v k : ℕ} (l : d ≤ v) (u : v < d+2^(k+4)) : v ∣ wide k d := by
  induction k generalizing d with
  | zero => exact in_span l u
  | succ k ih =>
    change v ∣ wide k d * wide k (d+2^(k+4))
    rw [show k+1+4=k+4+1 by omega,pow_succ] at u
    rcases lt_or_ge v (d+2^(k+4)) with h|h
    · exact dvd_mul_of_dvd_left (ih l h) _
    exact dvd_mul_of_dvd_right (ih h (by omega)) _

open Lean Elab Term in
elab "wideValue " k:num d:num : term => do
  return mkNatLit (wide k.getNat d.getNat)

def holds (m a b : ℕ) : Prop := ∀ v, a ≤ v → v < b → v ∣ m

theorem build {m a k : ℕ} (h : m = wide k a) : holds m a (a+2^(k+4)) :=
  fun _ l u => h.symm ▸ in_wide l u

theorem chain {a b c m n : ℕ} (l : holds m a b) (r : holds n b c) :
    holds (m*n) a c := by
  intro v x y
  rcases lt_or_ge v b with h|h
  · exact dvd_mul_of_dvd_left (l v x h) _
  exact dvd_mul_of_dvd_right (r v h y) _

end SkipD
