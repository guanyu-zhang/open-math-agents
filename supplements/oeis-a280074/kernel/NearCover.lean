import NearRows
import NearProof
import HighCover

namespace Near
open BigPair Cubic

def Area (h e a b : ℕ) : Prop :=
  ∀ p ∈ medium, h ≤ p → p < e → ∀ q ∈ medium, a ≤ q → q < b → q < p →
    NearPair p q (below (q+1))

def suitable (ps : List ℕ) := ps.length ≤ 8192 ∧ ∀ p ∈ ps, 3 ≤ p

set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem cap4100_fits : suitable cap4100 := by
  unfold suitable
  decide +kernel

theorem cap6100_fits : suitable cap6100 := by
  unfold suitable
  decide +kernel

theorem cap10000_fits : suitable cap10000 := by
  unfold suitable
  decide +kernel

theorem cap15000_fits : suitable cap15000 := by
  unfold suitable
  decide +kernel

theorem cap23000_fits : suitable cap23000 := by
  unfold suitable
  decide +kernel

theorem cap35000_fits : suitable cap35000 := by
  unfold suitable
  decide +kernel

theorem enough {q : ℕ} (u : q ≤ 35000) : suitable (below q) := by
  unfold below
  split
  · exact cap4100_fits
  split
  · exact cap6100_fits
  split
  · exact cap10000_fits
  split
  · exact cap15000_fits
  split
  · exact cap23000_fits
  exact cap35000_fits

theorem check_area {ps qs : List ℕ} {h d a w : ℕ}
    (upper : a+w ≤ 35000) (hp : columns h d = ps) (hq : columns a w = qs)
    (vc : covered ps qs) : Area h (h+d) a (a+w) := by
  intro p pm pl pu q qm ql qu lt
  have mp := cutout pm pl pu
  have mq := cutout qm ql qu
  rw [hp] at mp
  rw [hq] at mq
  obtain ⟨xs,mem,c,test⟩ := vc p mp q mq lt
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp (List.mem_filter.mp qm).1
  have b := enough (by omega : q+1 ≤ 35000)
  exact run_sound test (by omega) mem lt b.2 b.1

end Near
