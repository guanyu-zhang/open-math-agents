import FourBlock

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel10 : panel 145001 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel11 : panel 155501 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel12 : panel 166001 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel13 : panel 176501 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel14 : panel 187001 10500 = true := by decide +kernel

set_option maxRecDepth 60000 in
theorem bundle3 : panel 145001 52500 = true :=
  (@join 145001 10500 42000 panel10 (@join 155501 10500 31500 panel11 (@join 166001 10500 21000 panel12 (@join 176501 10500 10500 panel13 panel14))))

end PowerFour
