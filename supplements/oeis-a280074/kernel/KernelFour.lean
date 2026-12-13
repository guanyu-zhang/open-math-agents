import BridgeFour
import CombinedPairs

namespace PowerFour

theorem checked : reduced = true := of_slabs Blocks.baseTable Blocks.allPairs

theorem excludedFour : ¬PowerFive.earlier 4 := excludeReduced checked

theorem remainingThree :
    15629706728408103441368 < OMA.S_oeis_a280074.A034173 8 ↔
      ¬ CubeGap.remaining 3 := by
  rw [CubeGap.boundary]
  have h : ¬ CubeGap.remaining 4 := fun h => excludedFour ((CubeGap.reduce 4).mpr h)
  exact ⟨fun hh => hh.1, fun hh => ⟨hh,h⟩⟩

theorem toOriginal :
    ¬ CubeGap.remaining 3 → type_of% @OMA.S_oeis_a280074.main :=
  finalReduction checked

end PowerFour
