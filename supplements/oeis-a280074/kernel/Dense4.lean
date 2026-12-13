import DenseFour

namespace PowerFour.Dense

set_option maxHeartbeats 60000000 in
theorem case4_2 : initial 4 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case4_3 : initial 4 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case4_5 : initial 4 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case4_7 : initial 4 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case4_11 : initial 4 11 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case4_13 : initial 4 13 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case4_17 : initial 4 17 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case4_19 : initial 4 19 = true := by decide +kernel

theorem all4 : tiny.all (initial 4) = true := by
  simp only [tiny, List.all_cons, List.all_nil, case4_2, case4_3, case4_5, case4_7, case4_11, case4_13, case4_17, case4_19, Bool.and_self]

end PowerFour.Dense
