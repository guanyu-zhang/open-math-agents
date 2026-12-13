import FourBlock

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem smallOK : covers smallProduct low = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem largeLow : covers largeProduct low = true := by decide +kernel

end PowerFour
