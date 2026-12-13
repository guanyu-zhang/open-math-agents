import FiveSearch

namespace PowerFive.Grid20

def chunk0 : List Nat := [1753,1759,1777,1783]
def chunk1 : List Nat := [1787,1789,1801,1811]
def chunk2 : List Nat := [1823,1831,1847,1861]
def chunk3 : List Nat := [1867,1871,1873,1877]
def chunk4 : List Nat := [1879,1889,1901,1907]
def chunk5 : List Nat := [1913,1931,1933,1949]
def chunk6 : List Nat := [1951,1973,1979,1987]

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

end PowerFive.Grid20
