import DenseFour

namespace PowerFour.Dense

set_option maxHeartbeats 60000000 in
theorem case1_2 : initial 1 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case1_3 : initial 1 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case1_5 : initial 1 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case1_7 : initial 1 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case1_11 : initial 1 11 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case1_13 : initial 1 13 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case1_17 : initial 1 17 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case1_19 : initial 1 19 = true := by decide +kernel

theorem all1 : tiny.all (initial 1) = true := by
  simp only [tiny, List.all_cons, List.all_nil, case1_2, case1_3, case1_5, case1_7, case1_11, case1_13, case1_17, case1_19, Bool.and_self]

end PowerFour.Dense
