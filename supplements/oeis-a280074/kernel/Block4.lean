import FourBlock

namespace PowerFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel15 : panel 197501 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel16 : panel 208001 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel17 : panel 218501 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel18 : panel 229001 10500 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem panel19 : panel 239501 10518 = true := by decide +kernel

set_option maxRecDepth 60000 in
theorem bundle4 : panel 197501 52518 = true :=
  (@join 197501 10500 42018 panel15 (@join 208001 10500 31518 panel16 (@join 218501 10500 21018 panel17 (@join 229001 10500 10518 panel18 panel19))))

end PowerFour
