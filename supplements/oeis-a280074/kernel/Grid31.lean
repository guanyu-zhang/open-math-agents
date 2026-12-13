import FiveSearch

namespace PowerFive.Grid31

def chunk0 : List Nat := [4241,4243,4253,4259]
def chunk1 : List Nat := [4261,4271,4273,4283]
def chunk2 : List Nat := [4289,4297,4327,4337]
def chunk3 : List Nat := [4339,4349,4357,4363]
def chunk4 : List Nat := [4373,4391,4397,4409]
def chunk5 : List Nat := [4421,4423,4441,4447]
def chunk6 : List Nat := [4451,4457,4463,4481]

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

end PowerFive.Grid31
