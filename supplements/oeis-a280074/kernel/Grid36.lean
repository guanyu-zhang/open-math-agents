import FiveSearch

namespace PowerFive.Grid36

def chunk0 : List Nat := [5449,5471,5477,5479]
def chunk1 : List Nat := [5483,5501,5503,5507]
def chunk2 : List Nat := [5519,5521,5527,5531]
def chunk3 : List Nat := [5557,5563,5569,5573]
def chunk4 : List Nat := [5581,5591,5623,5639]
def chunk5 : List Nat := [5641,5647,5651,5653]
def chunk6 : List Nat := [5657,5659,5669,5683]

def part : List Nat := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6

set_option maxHeartbeats 60000000 in
theorem c0 : chunk0.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c1 : chunk1.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c2 : chunk2.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c3 : chunk3.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c4 : chunk4.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c5 : chunk5.all row = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c6 : chunk6.all row = true := by decide +kernel

theorem checked : part.all row = true := by
  simp only [part, List.all_append, c0, c1, c2, c3, c4, c5, c6, Bool.and_self]

end PowerFive.Grid36
