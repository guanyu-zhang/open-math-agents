import DenseFour

namespace PowerFour.Dense

set_option maxHeartbeats 60000000 in
theorem case3_2 : initial 3 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case3_3 : initial 3 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case3_5 : initial 3 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case3_7 : initial 3 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case3_11 : initial 3 11 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case3_13 : initial 3 13 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case3_17 : initial 3 17 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case3_19 : initial 3 19 = true := by decide +kernel

theorem all3 : tiny.all (initial 3) = true := by
  simp only [tiny, List.all_cons, List.all_nil, case3_2, case3_3, case3_5, case3_7, case3_11, case3_13, case3_17, case3_19, Bool.and_self]

end PowerFour.Dense
