import LargeFour

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice120 : interval 70901 71821 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice121 : interval 71821 72823 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice122 : interval 72823 73943 = true := by decide +kernel

end PowerFour
