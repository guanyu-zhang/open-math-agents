import ThreeConclusion
import CubicLanes
import MidBatch
import KernelFour

namespace Cubic

theorem atMostOne {n z : ℕ} {g : ℕ → ℕ} (a : Assignment n z g)
    {y w : ℕ} (hy : site n z y) (hw : site n z w)
    (h : 1200000 < g y) (k : 1200000 < g w) : y=w :=
  a.oneLarge MidCube.certified hy hw h k

theorem three (h : allHuge = true) (m : allLarge = true) (l : allLow = true) :
    ¬CubeGap.remaining 3 :=
  eliminate MidCube.certified h m l

theorem bound (h : allHuge = true) (m : allLarge = true) (l : allLow = true) :
    15629706728408103441368 < OMA.S_oeis_a280074.A034173 8 :=
  PowerFour.remainingThree.mpr (three h m l)

theorem conclusion (h : allHuge = true) (m : allLarge = true) (l : allLow = true) :
    type_of% @OMA.S_oeis_a280074.main :=
  PowerFour.toOriginal (three h m l)

theorem byGroups (h : longJobs = true) (m : pairJobs = true) (l : shortJobs = true) :
    type_of% @OMA.S_oeis_a280074.main :=
  conclusion (long_all h) (pair_all m) (short_all l)

end Cubic
