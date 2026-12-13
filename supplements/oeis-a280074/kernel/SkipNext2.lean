import SkipNext1
namespace SkipD
set_option maxHeartbeats 800000000
set_option maxRecDepth 120000
set_option Elab.async false

def r16 := wideValue 14 4444323
theorem h16 : holds r16 4444323 4706467 := build (k:=14) (by decide +kernel)
def r17 := wideValue 14 4706467
theorem h17 : holds r17 4706467 4968611 := build (k:=14) (by decide +kernel)
def r18 := wideValue 14 4968611
theorem h18 : holds r18 4968611 5230755 := build (k:=14) (by decide +kernel)
def r19 := wideValue 14 5230755
theorem h19 : holds r19 5230755 5492899 := build (k:=14) (by decide +kernel)
def r20 := wideValue 14 5492899
theorem h20 : holds r20 5492899 5755043 := build (k:=14) (by decide +kernel)
def r21 := wideValue 14 5755043
theorem h21 : holds r21 5755043 6017187 := build (k:=14) (by decide +kernel)
def r22 := wideValue 14 6017187
theorem h22 : holds r22 6017187 6279331 := build (k:=14) (by decide +kernel)
def r23 := wideValue 14 6279331
theorem h23 : holds r23 6279331 6541475 := build (k:=14) (by decide +kernel)

def prod2 := prod1*r16*r17*r18*r19*r20*r21*r22*r23
theorem holds_prod2 : holds prod2 250019 6541475 := (chain (chain (chain (chain (chain (chain (chain (chain holds_prod1 h16) h17) h18) h19) h20) h21) h22) h23)
#print axioms holds_prod2
end SkipD
