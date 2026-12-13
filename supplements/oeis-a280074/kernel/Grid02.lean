import FiveSearch

namespace PowerFive.Grid02

def chunk0 : List Nat := [31]
def chunk1 : List Nat := [37]

def part : List Nat := chunk0 ++ chunk1

set_option maxHeartbeats 60000000 in
theorem c0 : chunk0.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c1 : chunk1.all row = true := by decide +kernel

theorem checked : part.all row = true := by
  simp only [part, List.all_append, c0, c1, Bool.and_self]

end PowerFive.Grid02
