import MediumLink
import PackedResult
import AllBands

namespace Cubic

theorem remainingLow (l : allLow = true) : ¬ CubeGap.remaining 3 := by
  intro r
  obtain ⟨n,z,g,a⟩ := assign r
  exact split_bands a MidCube.certified hugeVerified Near.allPairs l

theorem boundLow (l : allLow = true) :
    15629706728408103441368 < OMA.S_oeis_a280074.A034173 8 :=
  PowerFour.remainingThree.mpr (remainingLow l)

theorem fromLow (l : allLow = true) : type_of% @OMA.S_oeis_a280074.main :=
  PowerFour.toOriginal (remainingLow l)

theorem fromShortJobs (l : shortJobs = true) : type_of% @OMA.S_oeis_a280074.main :=
  fromLow (short_all l)

end Cubic
