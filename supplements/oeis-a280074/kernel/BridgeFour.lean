import DenseResult
import RectFour

namespace PowerFour

theorem of_slabs {xs : List ℕ} (he : low = [17,19] ++ xs) (cert : slab xs xs = true) :
    reduced = true := by
  unfold reduced
  rw [List.all_eq_true]
  intro p hp
  rw [List.all_eq_true]
  intro q hq
  simp only [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq]
  by_cases ca : p ≤ 19
  · exact Or.inl (Or.inl (Or.inl ca))
  by_cases cb : q ≤ 19
  · exact Or.inl (Or.inl (Or.inr cb))
  have small (a : ℕ) (ha : a ∈ low) (l : ¬a ≤ 19) : a ∈ xs := by
    rw [he] at ha
    rcases List.mem_append.mp ha with h|h
    · simp at h
      omega
    · exact h
  have h := List.all_eq_true.mp (List.all_eq_true.mp cert p (small p hp ca)) q (small q hq cb)
  simp only [cell, Bool.or_eq_true, Nat.beq_eq] at h
  exact h.imp_left Or.inr

end PowerFour
