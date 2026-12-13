import FiveSearch

namespace PowerFive.Grid38

def chunk0 : List Nat := [5903,5923,5927,5939]
def chunk1 : List Nat := [5953,5981,5987]

def part : List Nat := chunk0 ++ chunk1

set_option maxHeartbeats 60000000 in
theorem c0 : chunk0.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c1 : chunk1.all row = true := by decide +kernel

theorem checked : part.all row = true := by
  simp only [part, List.all_append, c0, c1, Bool.and_self]

end PowerFive.Grid38
