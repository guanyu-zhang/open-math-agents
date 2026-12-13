import StepBridge
import FinalLink

namespace A280074.Steps
open OMA.R_oeis_a280074_R3 (H4)

theorem cubic : H4 := by
  apply cubic_of_assignments
  intro n z g a
  exact Cubic.split_final a MidCube.certified Cubic.hugeVerified Near.allPairs
    Dual.everyPair (Fan.finish Fan.Union.done)

theorem solved : type_of% @OMA.S_oeis_a280074.main :=
  OMA.R_oeis_a280074_R3.main witnesses fifth fourth cubic

end A280074.Steps
