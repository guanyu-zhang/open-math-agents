import FiveSearch

namespace PowerFive.Grid34

def chunk0 : List Nat := [4969,4973,4987,4993]
def chunk1 : List Nat := [4999,5003,5009,5011]
def chunk2 : List Nat := [5021,5023,5039,5051]
def chunk3 : List Nat := [5059,5077,5081,5087]
def chunk4 : List Nat := [5099,5101,5107,5113]
def chunk5 : List Nat := [5119,5147,5153,5167]
def chunk6 : List Nat := [5171,5179,5189,5197]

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

end PowerFive.Grid34
