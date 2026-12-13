import DenseFour

namespace PowerFour.Dense

set_option maxHeartbeats 60000000 in
theorem case2_2 : initial 2 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case2_3 : initial 2 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case2_5 : initial 2 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case2_7 : initial 2 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case2_11 : initial 2 11 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case2_13 : initial 2 13 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case2_17 : initial 2 17 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case2_19 : initial 2 19 = true := by decide +kernel

theorem all2 : tiny.all (initial 2) = true := by
  simp only [tiny, List.all_cons, List.all_nil, case2_2, case2_3, case2_5, case2_7, case2_11, case2_13, case2_17, case2_19, Bool.and_self]

end PowerFour.Dense
