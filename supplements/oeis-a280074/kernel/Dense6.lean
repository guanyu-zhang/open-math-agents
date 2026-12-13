import DenseFour

namespace PowerFour.Dense

set_option maxHeartbeats 60000000 in
theorem case6_2 : initial 6 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case6_3 : initial 6 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case6_5 : initial 6 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case6_7 : initial 6 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case6_11 : initial 6 11 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case6_13 : initial 6 13 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case6_17 : initial 6 17 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem case6_19 : initial 6 19 = true := by decide +kernel

theorem all6 : tiny.all (initial 6) = true := by
  simp only [tiny, List.all_cons, List.all_nil, case6_2, case6_3, case6_5, case6_7, case6_11, case6_13, case6_17, case6_19, Bool.and_self]

end PowerFour.Dense
