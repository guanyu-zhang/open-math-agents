import FiveSearch

namespace PowerFive.Grid05

def chunk0 : List Nat := [73]
def chunk1 : List Nat := [79]
def chunk2 : List Nat := [83]
def chunk3 : List Nat := [89]

def part : List Nat := chunk0 ++ chunk1 ++ chunk2 ++ chunk3

set_option maxHeartbeats 60000000 in
theorem c0 : chunk0.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c1 : chunk1.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c2 : chunk2.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c3 : chunk3.all row = true := by decide +kernel

theorem checked : part.all row = true := by
  simp only [part, List.all_append, c0, c1, c2, c3, Bool.and_self]

end PowerFive.Grid05
