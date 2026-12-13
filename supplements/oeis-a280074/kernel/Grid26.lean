import FiveSearch

namespace PowerFive.Grid26

def chunk0 : List Nat := [3083,3089,3109,3119]
def chunk1 : List Nat := [3121,3137,3163,3167]
def chunk2 : List Nat := [3169,3181,3187,3191]
def chunk3 : List Nat := [3203,3209,3217,3221]
def chunk4 : List Nat := [3229,3251,3253,3257]
def chunk5 : List Nat := [3259,3271,3299,3301]
def chunk6 : List Nat := [3307,3313,3319,3323]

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

end PowerFive.Grid26
