import SkipNext2
namespace SkipD
set_option maxHeartbeats 800000000
set_option maxRecDepth 120000
set_option Elab.async false

def r24 := wideValue 14 6541475
theorem h24 : holds r24 6541475 6803619 := build (k:=14) (by decide +kernel)
def r25 := wideValue 14 6803619
theorem h25 : holds r25 6803619 7065763 := build (k:=14) (by decide +kernel)
def r26 := wideValue 14 7065763
theorem h26 : holds r26 7065763 7327907 := build (k:=14) (by decide +kernel)
def r27 := wideValue 14 7327907
theorem h27 : holds r27 7327907 7590051 := build (k:=14) (by decide +kernel)
def r28 := wideValue 14 7590051
theorem h28 : holds r28 7590051 7852195 := build (k:=14) (by decide +kernel)
def r29 := wideValue 14 7852195
theorem h29 : holds r29 7852195 8114339 := build (k:=14) (by decide +kernel)
def r30 := wideValue 14 8114339
theorem h30 : holds r30 8114339 8376483 := build (k:=14) (by decide +kernel)
def r31 := wideValue 14 8376483
theorem h31 : holds r31 8376483 8638627 := build (k:=14) (by decide +kernel)

def prod3 := prod2*r24*r25*r26*r27*r28*r29*r30*r31
theorem holds_prod3 : holds prod3 250019 8638627 := (chain (chain (chain (chain (chain (chain (chain (chain holds_prod2 h24) h25) h26) h27) h28) h29) h30) h31)
#print axioms holds_prod3
end SkipD
