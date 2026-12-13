import FiveSearch

namespace PowerFive.Grid32

def chunk0 : List Nat := [4483,4493,4507,4513]
def chunk1 : List Nat := [4517,4519,4523,4547]
def chunk2 : List Nat := [4549,4561,4567,4583]
def chunk3 : List Nat := [4591,4597,4603,4621]
def chunk4 : List Nat := [4637,4639,4643,4649]
def chunk5 : List Nat := [4651,4657,4663,4673]
def chunk6 : List Nat := [4679,4691,4703,4721]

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

end PowerFive.Grid32
