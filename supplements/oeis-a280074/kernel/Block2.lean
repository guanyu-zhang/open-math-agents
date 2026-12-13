import FourBlock

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel5 : panel 92501 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel6 : panel 103001 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel7 : panel 113501 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel8 : panel 124001 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel9 : panel 134501 10500 = true := by decide +kernel

set_option maxRecDepth 60000 in
theorem bundle2 : panel 92501 52500 = true :=
  (@join 92501 10500 42000 panel5 (@join 103001 10500 31500 panel6 (@join 113501 10500 21000 panel7 (@join 124001 10500 10500 panel8 panel9))))

end PowerFour
