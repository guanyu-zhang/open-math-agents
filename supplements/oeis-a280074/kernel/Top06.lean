import LargeFour

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice18 : interval 41737 41851 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice19 : interval 41851 41947 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem slice20 : interval 41947 42019 = true := by decide +kernel

end PowerFour
