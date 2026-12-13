import ThreeCases

namespace Cubic

def allHuge : Bool := giants.all huge
def allLarge : Bool := medium.all (large medium)
def allLow : Bool := (small ++ medium).all low

theorem eliminate (cert : MidCube.certifiedRows MidCube.coeffs)
    (h : allHuge = true) (m : allLarge = true) (l : allLow = true) :
    ¬ CubeGap.remaining 3 := by
  intro r
  obtain ⟨n,z,g,a⟩ := assign r
  exact split_cases a cert h m l

end Cubic
