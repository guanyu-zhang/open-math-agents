import FiveSearch

namespace PowerFive.Grid25

def chunk0 : List Nat := [2843,2851,2857,2861]
def chunk1 : List Nat := [2879,2887,2897,2903]
def chunk2 : List Nat := [2909,2917,2927,2939]
def chunk3 : List Nat := [2953,2957,2963,2969]
def chunk4 : List Nat := [2971,2999,3001,3011]
def chunk5 : List Nat := [3019,3023,3037,3041]
def chunk6 : List Nat := [3049,3061,3067,3079]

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

end PowerFive.Grid25
