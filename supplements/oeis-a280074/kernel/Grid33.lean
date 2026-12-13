import FiveSearch

namespace PowerFive.Grid33

def chunk0 : List Nat := [4723,4729,4733,4751]
def chunk1 : List Nat := [4759,4783,4787,4789]
def chunk2 : List Nat := [4793,4799,4801,4813]
def chunk3 : List Nat := [4817,4831,4861,4871]
def chunk4 : List Nat := [4877,4889,4903,4909]
def chunk5 : List Nat := [4919,4931,4933,4937]
def chunk6 : List Nat := [4943,4951,4957,4967]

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

end PowerFive.Grid33
