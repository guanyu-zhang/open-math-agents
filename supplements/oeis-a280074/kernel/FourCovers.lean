import Block0
import Block1
import Block2
import Block3
import Block4

namespace PowerFour

theorem highValid : high.all valid = true :=
  show panel 40001 210018 = true from (@join 40001 52500 157518 bundle1 (@join 92501 52500 105018 bundle2 (@join 145001 52500 52518 bundle3 bundle4)))

theorem largeOK : covers largeProduct bases = true := by
  change (([2,3,5,7,11,13] ++ (low ++ high)).all valid) = true
  rw [← List.append_assoc, List.all_append, highValid]
  rw [Bool.and_eq_true]
  exact ⟨largeLow,rfl⟩

end PowerFour
