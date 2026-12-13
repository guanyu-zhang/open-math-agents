import FiveSearch

namespace PowerFive.Grid29

def chunk0 : List Nat := [3769,3779,3793,3797]
def chunk1 : List Nat := [3803,3821,3823,3833]
def chunk2 : List Nat := [3847,3851,3853,3863]
def chunk3 : List Nat := [3877,3881,3889,3907]
def chunk4 : List Nat := [3911,3917,3919,3923]
def chunk5 : List Nat := [3929,3931,3943,3947]
def chunk6 : List Nat := [3967,3989,4001,4003]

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

end PowerFive.Grid29
