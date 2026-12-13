import FiveSearch

namespace PowerFive.Grid30

def chunk0 : List Nat := [4007,4013,4019,4021]
def chunk1 : List Nat := [4027,4049,4051,4057]
def chunk2 : List Nat := [4073,4079,4091,4093]
def chunk3 : List Nat := [4099,4111,4127,4129]
def chunk4 : List Nat := [4133,4139,4153,4157]
def chunk5 : List Nat := [4159,4177,4201,4211]
def chunk6 : List Nat := [4217,4219,4229,4231]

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

end PowerFive.Grid30
