import FiveSearch

namespace PowerFive.Grid19

def chunk0 : List Nat := [1553,1559,1567,1571]
def chunk1 : List Nat := [1579,1583,1597,1601]
def chunk2 : List Nat := [1607,1609,1613,1619]
def chunk3 : List Nat := [1621,1627,1637,1657]
def chunk4 : List Nat := [1663,1667,1669,1693]
def chunk5 : List Nat := [1697,1699,1709,1721]
def chunk6 : List Nat := [1723,1733,1741,1747]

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

end PowerFive.Grid19
