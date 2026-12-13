import FiveSearch

namespace PowerFive.Grid37

def chunk0 : List Nat := [5689,5693,5701,5711]
def chunk1 : List Nat := [5717,5737,5741,5743]
def chunk2 : List Nat := [5749,5779,5783,5791]
def chunk3 : List Nat := [5801,5807,5813,5821]
def chunk4 : List Nat := [5827,5839,5843,5849]
def chunk5 : List Nat := [5851,5857,5861,5867]
def chunk6 : List Nat := [5869,5879,5881,5897]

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

end PowerFive.Grid37
