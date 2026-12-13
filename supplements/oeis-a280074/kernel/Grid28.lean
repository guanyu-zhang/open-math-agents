import FiveSearch

namespace PowerFive.Grid28

def chunk0 : List Nat := [3547,3557,3559,3571]
def chunk1 : List Nat := [3581,3583,3593,3607]
def chunk2 : List Nat := [3613,3617,3623,3631]
def chunk3 : List Nat := [3637,3643,3659,3671]
def chunk4 : List Nat := [3673,3677,3691,3697]
def chunk5 : List Nat := [3701,3709,3719,3727]
def chunk6 : List Nat := [3733,3739,3761,3767]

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

end PowerFive.Grid28
