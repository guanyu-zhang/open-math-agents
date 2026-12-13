import CubeTransfer
import FourBoundary

namespace A280074Checks

open OMA.S_oeis_a280074 (A034173 leastRunSd)

/-- No search result is an input to this theorem. Its right hand side
records exactly the two residual possibilities for an earlier run. -/
theorem strict_iff :
    15629706728408103441368 < A034173 8 ↔
      ¬CubeGap.remaining 3 ∧ ¬(PowerFour.test = false ∧ CubeGap.remaining 4) := by
  rw [CubeGap.boundary]
  have hf : CubeGap.remaining 4 → PowerFour.test = false := by
    intro h
    cases eq : PowerFour.test with
    | false => rfl
    | true => exact (PowerFour.excluded eq ((CubeGap.reduce 4).mpr h)).elim
  exact ⟨fun h => ⟨h.1,fun h' => h.2 h'.2⟩,fun h => ⟨h.1,fun hr => h.2 ⟨hf hr,hr⟩⟩⟩

/-- The type of the consequent is read directly from the platform.
The two pending exclusions are visible in the type. -/
theorem sufficient :
    PowerFour.test = true → ¬ CubeGap.remaining 3 → type_of% @OMA.S_oeis_a280074.main := by
  intro ht hc
  exact PowerFour.consequence ht (fun h => hc ((CubeGap.reduce 3).mp h))

theorem alternative :
    (1 ≤ leastRunSd 8 ∧ leastRunSd 8 ≤ 15629706728408103441368) ∧
    (1 ≤ A034173 8 ∧ A034173 8 ≤ 108111092880293127811946663766147737122) ∧
    ((type_of% @OMA.S_oeis_a280074.main) ∨
      CubeGap.remaining 3 ∨ (PowerFour.test = false ∧ CubeGap.remaining 4)) := by
  obtain ⟨hb,hn,hu,_⟩ := OMA.R_oeis_a280074_R1.bounds RunCertificates.runs
  refine ⟨hb,⟨hn,hu⟩,?_⟩
  by_cases h₃ : CubeGap.remaining 3
  · exact .inr (.inl h₃)
  by_cases h₄ : PowerFour.test = false ∧ CubeGap.remaining 4
  · exact .inr (.inr h₄)
  exact .inl ⟨8,by decide,ne_of_lt (lt_of_le_of_lt hb.2 (strict_iff.mpr ⟨h₃,h₄⟩))⟩

end A280074Checks
