import CubicResult
import HugeFinish

namespace Cubic

theorem hugeVerified : allHuge = true := BatchCube.complete

theorem remainingPairAndLow (m : allLarge = true) (l : allLow = true) :
    ¬ CubeGap.remaining 3 :=
  three hugeVerified m l

theorem lastBound (m : allLarge = true) (l : allLow = true) :
    15629706728408103441368 < OMA.S_oeis_a280074.A034173 8 :=
  bound hugeVerified m l

theorem fromChecks (m : allLarge = true) (l : allLow = true) :
    type_of% @OMA.S_oeis_a280074.main :=
  conclusion hugeVerified m l

theorem fromLanes (m : pairJobs = true) (l : shortJobs = true) :
    type_of% @OMA.S_oeis_a280074.main :=
  fromChecks (pair_all m) (short_all l)

end Cubic
