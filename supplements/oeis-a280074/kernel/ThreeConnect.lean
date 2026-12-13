import ThreeReject
import ThreeProducts
import ThreeMasks

namespace Cubic

theorem lowSmooth : smooth PowerFour.smallProduct 40000 := by
  apply certifySmooth PowerFour.smallOK smallFact
  intro p hp lo hi
  rcases List.mem_append.mp (PowerFour.inBases hp lo (by omega)) with h | h
  · exact h
  obtain ⟨i,_,e⟩ := List.mem_range'.mp (List.mem_filter.mp h).1
  omega

theorem highSmooth : smooth PowerFour.largeProduct 250018 :=
  certifySmooth PowerFour.largeOK largeFact (fun _ => PowerFour.inBases)

/-- The common signature requires a factor of exact order two in each entry. -/
structure Necessary (n z : ℕ) : Prop where
  pos : 1 ≤ n
  cap : n+7 ≤ top
  lower : n ≤ z
  upper : z ≤ n+7
  phase : z%16 = 8
  square : ∀ i < 8, ∃ p : ℕ, p.Prime ∧ (n+i).factorization p = 2

theorem Necessary.accepted {n z : ℕ} (h : Necessary n z) : reject n ≠ true := by
  have hn := h.pos
  intro he
  simp only [reject, Bool.or_eq_true, List.any_eq_true] at he
  have lt (i : ℕ) (hi : i ∈ ([0,1,2,3,4,5,6,7] : List ℕ)) : i < 8 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  rcases he with ((⟨i,hi,hb⟩|⟨i,hi,hb⟩)|⟨i,hi,hb⟩)
  · obtain ⟨p,hp,hp'⟩ := h.square i (lt i hi)
    exact noTwo_sound lowSmooth (by decide) hb (by omega) hp hp'
  · obtain ⟨p,hp,hp'⟩ := h.square i (lt i hi)
    exact noTwo_sound highSmooth (by decide) hb (by omega) hp hp'
  · obtain ⟨p,hp,hp'⟩ := h.square i (lt i hi)
    exact noTwo_sound highSmooth (by decide) hb (by omega) hp hp'

end Cubic
