import FiveSearch

namespace PowerFive.Grid27

def chunk0 : List Nat := [3329,3331,3343,3347]
def chunk1 : List Nat := [3359,3361,3371,3373]
def chunk2 : List Nat := [3389,3391,3407,3413]
def chunk3 : List Nat := [3433,3449,3457,3461]
def chunk4 : List Nat := [3463,3467,3469,3491]
def chunk5 : List Nat := [3499,3511,3517,3527]
def chunk6 : List Nat := [3529,3533,3539,3541]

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

end PowerFive.Grid27
