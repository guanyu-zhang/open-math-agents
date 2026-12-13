import MidCheck
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MidCube

def certifiedRows (ms : List ℕ) : Prop :=
  ∀ m ∈ ms, ∀ n ∈ coeffs, n ≤ m → ∃ code, verify m n code = true

theorem certified_append {xs ys : List ℕ} :
    certifiedRows (xs ++ ys) ↔ certifiedRows xs ∧ certifiedRows ys := by
  constructor
  · intro h
    exact ⟨fun m hm => h m (List.mem_append.mpr (.inl hm)),
      fun m hm => h m (List.mem_append.mpr (.inr hm))⟩
  · intro h m hm
    exact (List.mem_append.mp hm).elim (h.1 m) (h.2 m)

theorem single {m : ℕ} {ns cs : List ℕ} (h : List.isEqv ns cs (verify m) = true) :
    ∀ n ∈ ns, ∃ code, verify m n code = true := by
  induction ns generalizing cs with
  | nil => simp
  | cons n ns ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      rw [List.isEqv_cons_cons,Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ho
      · exact ⟨c,h.1⟩
      · exact ih h.2 _ ho

theorem part_sound {ms : List ℕ} {rows : List (List ℕ)}
    (h : validGroup ms rows = true) : certifiedRows ms := by
  induction ms generalizing rows with
  | nil => simp [certifiedRows]
  | cons m ms ih =>
    cases rows with
    | nil => simp [validGroup] at h
    | cons r rows =>
      rw [validGroup, Bool.and_eq_true] at h
      intro t ht n hn lo
      rcases List.mem_cons.mp ht with rfl|ho
      · exact single h.1 n (List.mem_filter.mpr ⟨hn,Nat.ble_eq.mpr lo⟩)
      · exact ih h.2 _ ho n hn lo

set_option maxRecDepth 60000 in
set_option maxHeartbeats 60000000 in
theorem exactCoeffs : coeffs = (List.range 9045).filter relevant := by decide +kernel

theorem included {m d : ℕ} (lo : 12 ≤ m) (hi : m ≤ 9044) (h8 : ¬ 8 ∣ m)
    (hd : d.Prime) (dv : d^2 ∣ m) : m ∈ coeffs := by
  have ht : d < 96 := by
    by_contra! h
    have : 96^2 ≤ m := le_trans (Nat.pow_le_pow_left h 2) (Nat.le_of_dvd (by omega) dv)
    omega
  have all : ∀ v < 96, Nat.Prime v → v ∣ carrier ∧ ¬ v*v ∣ carrier := by decide +kernel
  have hc := all _ ht hd
  have dvd := Nat.dvd_gcd dv (pow_dvd_pow_of_dvd hc.1 2)
  rw [exactCoeffs]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega),?_⟩
  change (Nat.ble 12 m && !(Nat.beq (m%8) 0) &&
    !(Nat.beq (carrier % Nat.gcd m (carrier^2)) 0)) = true
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq,
    ← Bool.not_eq_true, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨⟨lo,h8⟩,fun h => hc.2 (by rw [← pow_two]; exact dvd.trans h)⟩

end MidCube
