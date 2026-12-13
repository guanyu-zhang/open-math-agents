import DenseFour

namespace PowerFour.Dense

set_option maxHeartbeats 60000000 in
theorem case5_2 : initial 5 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case5_3 : initial 5 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case5_5 : initial 5 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case5_7 : initial 5 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case5_11 : initial 5 11 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case5_13 : initial 5 13 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case5_17 : initial 5 17 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case5_19 : initial 5 19 = true := by decide +kernel

theorem all5 : tiny.all (initial 5) = true := by
  simp only [tiny, List.all_cons, List.all_nil, case5_2, case5_3, case5_5, case5_7, case5_11, case5_13, case5_17, case5_19, Bool.and_self]

end PowerFour.Dense
