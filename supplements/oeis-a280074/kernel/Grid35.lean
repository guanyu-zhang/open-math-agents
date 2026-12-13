import FiveSearch

namespace PowerFive.Grid35

def chunk0 : List Nat := [5209,5227,5231,5233]
def chunk1 : List Nat := [5237,5261,5273,5279]
def chunk2 : List Nat := [5281,5297,5303,5309]
def chunk3 : List Nat := [5323,5333,5347,5351]
def chunk4 : List Nat := [5381,5387,5393,5399]
def chunk5 : List Nat := [5407,5413,5417,5419]
def chunk6 : List Nat := [5431,5437,5441,5443]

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

end PowerFive.Grid35
