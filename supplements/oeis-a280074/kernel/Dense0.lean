import DenseFour

namespace PowerFour.Dense

set_option maxHeartbeats 60000000 in
theorem case0_2 : initial 0 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case0_3 : initial 0 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case0_5 : initial 0 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case0_7 : initial 0 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case0_11 : initial 0 11 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case0_13 : initial 0 13 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case0_17 : initial 0 17 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case0_19 : initial 0 19 = true := by decide +kernel

theorem all0 : tiny.all (initial 0) = true := by
  simp only [tiny, List.all_cons, List.all_nil, case0_2, case0_3, case0_5, case0_7, case0_11, case0_13, case0_17, case0_19, Bool.and_self]

end PowerFour.Dense
