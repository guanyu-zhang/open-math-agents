import FourBlock

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel0 : panel 40001 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel1 : panel 50501 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel2 : panel 61001 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel3 : panel 71501 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel4 : panel 82001 10500 = true := by decide +kernel

set_option maxRecDepth 60000 in
theorem bundle1 : panel 40001 52500 = true :=
  (@join 40001 10500 42000 panel0 (@join 50501 10500 31500 panel1 (@join 61001 10500 21000 panel2 (@join 71501 10500 10500 panel3 panel4))))

end PowerFour
