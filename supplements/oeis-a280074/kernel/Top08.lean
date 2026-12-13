import LargeFour

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice24 : interval 42331 42409 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice25 : interval 42409 42491 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice26 : interval 42491 42643 = true := by decide +kernel

end PowerFour
