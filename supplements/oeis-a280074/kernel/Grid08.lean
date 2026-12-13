import FiveSearch

namespace PowerFive.Grid08

def chunk0 : List Nat := [227,229]
def chunk1 : List Nat := [233,239]
def chunk2 : List Nat := [241,251]
def chunk3 : List Nat := [257,263]
def chunk4 : List Nat := [269,271]
def chunk5 : List Nat := [277,281]

def part : List Nat := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5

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

theorem checked : part.all row = true := by
  simp only [part, List.all_append, c0, c1, c2, c3, c4, c5, Bool.and_self]

end PowerFive.Grid08
