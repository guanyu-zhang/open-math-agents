import LargeFour

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice132 : interval 88337 90793 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice133 : interval 90793 93523 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice134 : interval 93523 96643 = true := by decide +kernel

end PowerFour
