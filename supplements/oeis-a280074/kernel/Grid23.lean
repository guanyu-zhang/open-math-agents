import FiveSearch

namespace PowerFive.Grid23

def chunk0 : List Nat := [2399,2411,2417,2423]
def chunk1 : List Nat := [2437,2441,2447,2459]
def chunk2 : List Nat := [2467,2473,2477,2503]
def chunk3 : List Nat := [2521,2531,2539,2543]
def chunk4 : List Nat := [2549,2551,2557,2579]
def chunk5 : List Nat := [2591,2593,2609,2617]
def chunk6 : List Nat := [2621,2633,2647,2657]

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

end PowerFive.Grid23
