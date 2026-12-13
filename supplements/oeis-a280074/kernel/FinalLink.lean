import MediumConclusion
import DualFinish
import FanConclusion
import FanUnion

namespace A280074
open OMA.S_oeis_a280074 (leastRunSd A034173)

theorem noTripleRun : ¬ CubeGap.remaining 3 := by
  intro h
  obtain ⟨n,z,g,a⟩ := Cubic.assign h
  exact Cubic.split_final a MidCube.certified Cubic.hugeVerified Near.allPairs
    Dual.everyPair (Fan.finish Fan.Union.done)

theorem strict :
    15629706728408103441368 < OMA.S_oeis_a280074.A034173 8 :=
  PowerFour.remainingThree.mpr noTripleRun

theorem separation :
    1 ≤ leastRunSd 8 ∧ leastRunSd 8 ≤ 15629706728408103441368 ∧
    15629706728408103441368 < A034173 8 ∧
    A034173 8 ≤ 108111092880293127811946663766147737122 := by
  obtain ⟨⟨l,u⟩,⟨_,v⟩,_⟩ := EightSieve.alternative
  exact ⟨l,u,strict,v⟩

theorem main : type_of% @OMA.S_oeis_a280074.main :=
  PowerFour.toOriginal noTripleRun

end A280074
