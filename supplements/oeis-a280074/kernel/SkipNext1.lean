import SkipRanges
namespace SkipD
set_option maxHeartbeats 800000000
set_option maxRecDepth 120000
set_option Elab.async false

def r8 := wideValue 14 2347171
theorem h8 : holds r8 2347171 2609315 := build (k:=14) (by decide +kernel)
def r9 := wideValue 14 2609315
theorem h9 : holds r9 2609315 2871459 := build (k:=14) (by decide +kernel)
def r10 := wideValue 14 2871459
theorem h10 : holds r10 2871459 3133603 := build (k:=14) (by decide +kernel)
def r11 := wideValue 14 3133603
theorem h11 : holds r11 3133603 3395747 := build (k:=14) (by decide +kernel)
def r12 := wideValue 14 3395747
theorem h12 : holds r12 3395747 3657891 := build (k:=14) (by decide +kernel)
def r13 := wideValue 14 3657891
theorem h13 : holds r13 3657891 3920035 := build (k:=14) (by decide +kernel)
def r14 := wideValue 14 3920035
theorem h14 : holds r14 3920035 4182179 := build (k:=14) (by decide +kernel)
def r15 := wideValue 14 4182179
theorem h15 : holds r15 4182179 4444323 := build (k:=14) (by decide +kernel)

def prod1 := prod*r8*r9*r10*r11*r12*r13*r14*r15
theorem holds_prod1 : holds prod1 250019 4444323 := (chain (chain (chain (chain (chain (chain (chain (chain holds_prod h8) h9) h10) h11) h12) h13) h14) h15)
#print axioms holds_prod1
end SkipD
