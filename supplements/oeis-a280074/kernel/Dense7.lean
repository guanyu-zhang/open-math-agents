import DenseFour

namespace PowerFour.Dense

set_option maxHeartbeats 60000000 in
theorem case7_2 : initial 7 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case7_3 : initial 7 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case7_5 : initial 7 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case7_7 : initial 7 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case7_11 : initial 7 11 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case7_13 : initial 7 13 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case7_17 : initial 7 17 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case7_19 : initial 7 19 = true := by decide +kernel

theorem all7 : tiny.all (initial 7) = true := by
  simp only [tiny, List.all_cons, List.all_nil, case7_2, case7_3, case7_5, case7_7, case7_11, case7_13, case7_17, case7_19, Bool.and_self]

end PowerFour.Dense
