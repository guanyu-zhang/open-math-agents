import SkipPack

namespace SkipD
set_option maxHeartbeats 800000000
set_option maxRecDepth 120000
set_option Elab.async false

def r0 := wideValue 14 250019
theorem h0 : holds r0 250019 512163 := build (k:=14) (by decide +kernel)
def r1 := wideValue 14 512163
theorem h1 : holds r1 512163 774307 := build (k:=14) (by decide +kernel)
def r2 := wideValue 14 774307
theorem h2 : holds r2 774307 1036451 := build (k:=14) (by decide +kernel)
def r3 := wideValue 14 1036451
theorem h3 : holds r3 1036451 1298595 := build (k:=14) (by decide +kernel)
def r4 := wideValue 14 1298595
theorem h4 : holds r4 1298595 1560739 := build (k:=14) (by decide +kernel)
def r5 := wideValue 14 1560739
theorem h5 : holds r5 1560739 1822883 := build (k:=14) (by decide +kernel)
def r6 := wideValue 14 1822883
theorem h6 : holds r6 1822883 2085027 := build (k:=14) (by decide +kernel)
def r7 := wideValue 14 2085027
theorem h7 : holds r7 2085027 2347171 := build (k:=14) (by decide +kernel)

def prod := r0*r1*r2*r3*r4*r5*r6*r7
theorem holds_prod : holds prod 250019 2347171 :=
  chain (chain (chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5) h6) h7

#print axioms holds_prod
end SkipD
