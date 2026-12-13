import FiveSearch

namespace PowerFive.Grid39

def chunk0 : List Nat := [6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101]
def chunk1 : List Nat := [6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217]
def chunk2 : List Nat := [6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317]
def chunk3 : List Nat := [6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421]
def chunk4 : List Nat := [6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563]
def chunk5 : List Nat := [6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679]

def part : List Nat := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5

set_option maxHeartbeats 60000000 in
theorem c0 : chunk0.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c1 : chunk1.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c2 : chunk2.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c3 : chunk3.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c4 : chunk4.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c5 : chunk5.all giant = true := by decide +kernel

theorem checked : part.all giant = true := by
  simp only [part, List.all_append, c0, c1, c2, c3, c4, c5, Bool.and_self]

end PowerFive.Grid39
