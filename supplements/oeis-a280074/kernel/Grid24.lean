import FiveSearch

namespace PowerFive.Grid24

def chunk0 : List Nat := [2659,2663,2671,2677]
def chunk1 : List Nat := [2683,2687,2689,2693]
def chunk2 : List Nat := [2699,2707,2711,2713]
def chunk3 : List Nat := [2719,2729,2731,2741]
def chunk4 : List Nat := [2749,2753,2767,2777]
def chunk5 : List Nat := [2789,2791,2797,2801]
def chunk6 : List Nat := [2803,2819,2833,2837]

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

end PowerFive.Grid24
