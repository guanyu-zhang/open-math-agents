import FiveSearch

namespace PowerFive.Grid22

def chunk0 : List Nat := [2207,2213,2221,2237]
def chunk1 : List Nat := [2239,2243,2251,2267]
def chunk2 : List Nat := [2269,2273,2281,2287]
def chunk3 : List Nat := [2293,2297,2309,2311]
def chunk4 : List Nat := [2333,2339,2341,2347]
def chunk5 : List Nat := [2351,2357,2371,2377]
def chunk6 : List Nat := [2381,2383,2389,2393]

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

end PowerFive.Grid22
