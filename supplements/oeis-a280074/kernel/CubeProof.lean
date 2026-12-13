import CubeCheck
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CubeGap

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
theorem exactCoeffs : coeffs = (List.range 1954).filter relevant := by decide +kernel

theorem included {m d : ℕ} (lo : 4 ≤ m) (hi : m ≤ 1953)
    (hd : 2 ≤ d) (dv : d^2 ∣ m) : m ∈ coeffs := by
  have ht : d ≤ 44 := by
    by_contra! h
    have : 45^2 ≤ m := le_trans (Nat.pow_le_pow_left h 2) (Nat.le_of_dvd (by omega) dv)
    omega
  rw [exactCoeffs]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega),?_⟩
  rw [relevant, Bool.and_eq_true, Nat.ble_eq, List.any_eq_true]
  exact ⟨lo,d,List.mem_range'.mpr ⟨d-2,by omega,by omega⟩,
    Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp dv)⟩

end CubeGap
