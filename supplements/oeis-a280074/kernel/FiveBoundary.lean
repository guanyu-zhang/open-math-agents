import FiveTransfer

namespace PowerFive
open OMA.S_oeis_a280074 (leastRunSd A034173 sig)
open OMA.R_oeis_a280074_R1 (bounds)

/-- The precise remaining cases for the strict lower bound on the
least eight-run with a common signature. -/
def earlier (e : ℕ) : Prop :=
  ∃ n z : ℕ, 1 ≤ n ∧ n ≤ 15629706728408103441368 ∧ n ≤ z ∧ z ≤ n+7 ∧
    8 ∣ z ∧ z.factorization 2 = e ∧ ∀ i < 8, sig (n+i) = sig n

theorem earlier_le {e : ℕ} (h : earlier e) : A034173 8 ≤ 15629706728408103441368 := by
  obtain ⟨n,_,hn,hx,_,_,_,_,hs⟩ := h
  have hm : n ∈ {k : ℕ | 1 ≤ k ∧ ∀ i < 8, sig (k+i) = sig k} := ⟨hn,hs⟩
  exact le_trans (Nat.sInf_le hm) hx

theorem boundary :
    15629706728408103441368 < A034173 8 ↔ ¬earlier 3 ∧ ¬earlier 4 := by
  constructor
  · intro h
    exact ⟨fun h₃ => (not_le.mpr h) (earlier_le h₃),fun h₄ => (not_le.mpr h) (earlier_le h₄)⟩
  rintro ⟨h₃,h₄⟩
  by_contra! hx
  obtain ⟨_,hn,_,hs⟩ := bounds RunCertificates.runs
  obtain ⟨z,e,lo,up,hz,eq,he,hf,_⟩ := restrict hn hx hs
  rcases (show e = 3 ∨ e = 4 by omega) with h|h
  · exact h₃ ⟨_,z,hn,hx,lo,up,hz,eq.symm.trans h,hs⟩
  · exact h₄ ⟨_,z,hn,hx,lo,up,hz,eq.symm.trans h,hs⟩

theorem consequence :
    (¬earlier 3 ∧ ¬earlier 4) → type_of% @OMA.S_oeis_a280074.main := by
  intro h
  have hb := (bounds RunCertificates.runs).1.2
  exact ⟨8,by decide,ne_of_lt (lt_of_le_of_lt hb (boundary.mpr h))⟩

end PowerFive
