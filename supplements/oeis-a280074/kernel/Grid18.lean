import FiveSearch

namespace PowerFive.Grid18

def chunk0 : List Nat := [1327,1361,1367,1373]
def chunk1 : List Nat := [1381,1399,1409,1423]
def chunk2 : List Nat := [1427,1429,1433,1439]
def chunk3 : List Nat := [1447,1451,1453,1459]
def chunk4 : List Nat := [1471,1481,1483,1487]
def chunk5 : List Nat := [1489,1493,1499,1511]
def chunk6 : List Nat := [1523,1531,1543,1549]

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

end PowerFive.Grid18
