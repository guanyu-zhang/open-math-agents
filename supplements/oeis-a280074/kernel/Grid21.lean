import FiveSearch

namespace PowerFive.Grid21

def chunk0 : List Nat := [1993,1997,1999,2003]
def chunk1 : List Nat := [2011,2017,2027,2029]
def chunk2 : List Nat := [2039,2053,2063,2069]
def chunk3 : List Nat := [2081,2083,2087,2089]
def chunk4 : List Nat := [2099,2111,2113,2129]
def chunk5 : List Nat := [2131,2137,2141,2143]
def chunk6 : List Nat := [2153,2161,2179,2203]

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

end PowerFive.Grid21
