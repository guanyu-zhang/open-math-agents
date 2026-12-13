import VectorProof
import Mathlib.Data.Nat.Factorial.Basic

namespace SkipD
open Cubic

def test (r d : ℕ) : Bool :=
  !(r%d == 0) || (!(r/d%d == 0) && nonSquare (r/d))

def squareCheck (r : ℕ) : ℕ → ℕ → Bool
  | 0, d => Nat.ble (r+1) (d*d*d) || test r d
  | k+1, d => Nat.ble (r+1) (d*d*d) ||
    Nat.beq (Nat.gcd r (Nat.ascFactorialBinary d (2^(k+1)))) 1 ||
      (squareCheck r k d && squareCheck r k (d+2^k))

def advance (r : ℕ) (k : ℕ) : ℕ → ℕ → Bool
  | 0, d => Nat.ble (r+1) (d*d*d)
  | n+1, d => Nat.ble (r+1) (d*d*d) ||
      (squareCheck r k d && advance r k n (d+2^k))

theorem factor {d v k : ℕ} (l : d ≤ v) (u : v < d+k) :
    v ∣ Nat.ascFactorialBinary d k := by
  rw [← Nat.ascFactorial_eq_ascFactorialBinary]
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.ascFactorial_succ]
    rcases LE.le.eq_or_lt (by omega : v ≤ d+k) with e | lt
    · rw [e]; exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (ih lt) _

theorem inner {r d k v : ℕ} (large : 1 < d) (h : squareCheck r k d = true)
    (l : d ≤ v) (u : v < d+2^k) (le : v*v*v ≤ r) : test r v = true := by
  have ge : d*d*d ≤ r := (Nat.mul_le_mul (Nat.mul_le_mul l l) l).trans le
  induction k generalizing d with
  | zero =>
    rw [squareCheck,Bool.or_eq_true,Nat.ble_eq] at h
    rw [pow_zero] at u
    rw [show v=d by omega]; exact h.resolve_left (by omega)
  | succ k ih =>
    rw [squareCheck,Bool.or_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,
        Bool.and_eq_true] at h
    rcases h with (bad | gcd) | pair
    · omega
    · have nd : ¬ v ∣ r := by
        intro hv
        have h1 := Nat.dvd_gcd hv (factor l u)
        rw [gcd] at h1
        have := Nat.eq_one_of_dvd_one h1
        omega
      simp [test,← Nat.dvd_iff_mod_eq_zero,nd]
    rcases lt_or_ge v (d+2^k) with lt|ll
    · exact ih large pair.1 l lt ge
    rw [pow_succ] at u
    exact ih (by omega) pair.2 ll (by omega) ((Nat.mul_le_mul (Nat.mul_le_mul ll ll) ll).trans le)

theorem cover {r d k n : ℕ} (large : 1 < d) (pass : advance r k n d = true) :
    r < (d+n*2^k)^3 ∧ (∀ v, d ≤ v → v*v*v ≤ r → test r v = true) := by
  induction n generalizing d with
  | zero =>
    rw [advance,Nat.ble_eq] at pass
    constructor
    · simpa [pow_succ,Nat.lt_iff_add_one_le] using pass
    intro v l le
    have := (Nat.mul_le_mul (Nat.mul_le_mul l l) l).trans le
    omega
  | succ n ih =>
    rw [advance,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at pass
    rw [add_mul,one_mul,show d+(n*2^k+2^k)=d+2^k+n*2^k by omega]
    rcases pass with stop|pair
    · have h : r < d^3 := by simpa [pow_succ,Nat.lt_iff_add_one_le] using stop
      refine ⟨h.trans_le (Nat.pow_le_pow_left (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)) _),?_⟩
      intro v l le
      have := (Nat.mul_le_mul (Nat.mul_le_mul l l) l).trans le
      omega
    obtain ⟨bound,more⟩ := ih (d:=d+2^k) (large.trans_le (Nat.le_add_right _ _)) pair.2
    refine ⟨bound,?_⟩
    intro v lv le
    rcases lt_or_ge v (d+2^k) with lt|ll
    · exact inner large pair.1 lv lt le
    exact more v ll le

theorem back {r d f : ℕ} (bound : r < (d+f)^3)
    (steps : ∀ v, d ≤ v → v*v*v ≤ r → test r v = true) :
    roughTest f r d = true := by
  induction f generalizing d with
  | zero =>
    rw [roughTest,Nat.ble_eq]
    simpa [pow_succ,Nat.lt_iff_add_one_le] using bound
  | succ f ih =>
    rw [roughTest,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true]
    by_cases e : r < d*d*d
    · exact Or.inl e
    right
    exact ⟨steps d le_rfl (by omega),ih (by rwa [show d+1+f=d+(f+1) by omega])
      (fun v l => steps v (by omega))⟩

theorem sped {r d f k n : ℕ} (large : 1 < d) (le : n*2^k ≤ f)
    (pass : advance r k n d = true) : roughTest f r d = true := by
  obtain ⟨bound,steps⟩ := cover large pass
  exact back (bound.trans_le (Nat.pow_le_pow_left (Nat.add_le_add_left le _) _)) steps

end SkipD
