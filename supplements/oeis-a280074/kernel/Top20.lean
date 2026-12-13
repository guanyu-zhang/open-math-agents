import LargeFour

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice60 : interval 47501 47657 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice61 : interval 47657 47819 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice62 : interval 47819 48017 = true := by decide +kernel

end PowerFour
