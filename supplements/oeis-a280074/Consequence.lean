import RunWitness
import Sieve

/-! This file makes the exact interface to the finite enumeration explicit. -/
namespace EightSieve
open OMA.R_oeis_a280074_R1
open OMA.S_oeis_a280074 (leastRunSd A034173)

/-- Any failure of the strict lower bound supplies an interval that
the enumeration must encounter. The two upper bounds are unconditional. -/
theorem alternative :
    (1 ≤ leastRunSd 8 ∧ leastRunSd 8 ≤ 15629706728408103441368) ∧
    (1 ≤ A034173 8 ∧ A034173 8 ≤ 108111092880293127811946663766147737122) ∧
    (15629706728408103441368 < A034173 8 ∨
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 15629706728408103441368 ∧
        ∀ i : ℕ, i < 8 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
          p^3 ∣ n+i ∧ q^2 ∣ n+i) := by
  obtain ⟨ha,hb,hc,hd⟩ := bounds RunCertificates.runs
  refine ⟨ha,⟨hb,hc⟩,?_⟩
  rcases lt_or_ge 15629706728408103441368 (A034173 8) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨_,hb,h,required hb hd⟩

/-- The finite exclusion alone suffices for the exact upstream target. -/
theorem reduceToEnumeration : H2 → type_of% @OMA.S_oeis_a280074.main :=
  OMA.R_oeis_a280074_R1.main RunCertificates.runs

end EightSieve
