import HighConnect
import NearGlue
import ThreeConclusion

namespace Cubic

theorem medium_sound {n z x y e : ℕ} {g : ℕ → ℕ}
    (a : Assignment n z g) (hx : site n z x) (hy : site n z y)
    (cap : g x ≤ 1200000) (lt : g y < g x) (high : 3000 < g y)
    (rest : ∀ u, site n z u → u ≠ e → u ≠ x → u ≠ y → g u < g y)
    (checked : ∀ p ∈ medium, ∀ q ∈ medium, q < p → Near.Good p q) : False := by
  have px := a.assigned x hx
  have py := a.assigned y hy
  have xp := in_medium px.prime (by omega) cap
  have yp := in_medium py.prime high (by omega)
  rcases checked _ xp _ yp lt with far|close
  · exact BigPair.no_assignment a hx hy lt rest far
  have ne : y ≠ x := fun h => lt.ne (congrArg g h)
  obtain ⟨lx,ux,_⟩ := hx
  obtain ⟨ly,uy,_⟩ := hy
  have seen := close x y px.cube py.cube (ux.trans a.cap) (Ne.symm ne) (by omega) (by omega)
  apply a.toNecessary.accepted
  refine detects (e:=e) (by omega) (by omega) a.lower a.upper a.phase ?_ seen
  intro u lu uu nz he
  have hu : site n z u := ⟨lu,uu,nz⟩
  by_cases bx : u=x
  · exact Or.inl ((anchorBit (by omega)).mpr bx)
  have pu := a.assigned u hu
  have bound : g u < g y + 1 := by
    by_cases by' : u=y
    · rw [by']; omega
    exact Nat.lt_succ_of_le (rest u hu (he rfl) bx by').le
  exact Or.inr ⟨g u, BigPair.lower_mem pu.low pu.prime bound,pu.low,pu.cube⟩

/-- Remove the exceptional position, if any. Of the remaining positions,
choose the largest two bases. This is exhaustive even when there is more
than one suitable prime per integer. -/
theorem split_bands {n z : ℕ} {g : ℕ → ℕ}
    (a : Assignment n z g) (cert : MidCube.certifiedRows MidCube.coeffs)
    (hi : giants.all huge = true) (pairs : ∀ p ∈ medium, ∀ q ∈ medium, q < p → Near.Good p q)
    (lo : (small ++ medium).all low = true) : False := by
  obtain ⟨e,he,other⟩ : ∃ e : ℕ, (e=z ∨ site n z e ∧ 1200000 < g e) ∧
      ∀ y, site n z y → y ≠ e → g y ≤ 1200000 := by
    by_cases h : ∃ e, site n z e ∧ 1200000 < g e
    · obtain ⟨e,s,b⟩ := h
      exact ⟨e,Or.inr ⟨s,b⟩,fun y sy ne => le_of_not_gt fun t =>
        ne (a.oneLarge cert sy s t b)⟩
    exact ⟨z,Or.inl rfl,fun y sy _ => le_of_not_gt fun t => h ⟨y,sy,t⟩⟩
  let d := (sites n z).erase e
  have count : 6 ≤ d.card := by
    have l : (sites n z).card-1 ≤ d.card := Finset.pred_card_le_card_erase
    rwa [seven a.toNecessary] at l
  have ds (t : ℕ) (h : t ∈ d) : site n z t := in_sites.mp (Finset.mem_erase.mp h).2
  obtain ⟨x,hx,mx⟩ := d.exists_max_image g (Finset.card_pos.mp (by omega))
  have dx := ds _ hx
  have ux := other x dx (Finset.mem_erase.mp hx).1
  have ex : (d.erase x).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
  obtain ⟨y,hy,my⟩ := (d.erase x).exists_max_image g ex
  have sy := ds y (Finset.mem_erase.mp hy).2
  have bound (t : ℕ) (ht : site n z t) (ne : t ≠ e) (nx : t ≠ x) :
      g t < g x ∧ g t ≤ g y := by
    have mem : t ∈ d := Finset.mem_erase.mpr ⟨ne,in_sites.mpr ht⟩
    exact ⟨lt_of_le_of_ne (mx t mem) (fun hh => nx (a.inj ht dx hh)),
      my t (Finset.mem_erase.mpr ⟨nx,mem⟩)⟩
  rcases lt_or_ge 3000 (g y) with big|tiny
  · have lt := (bound y sy (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      (Finset.mem_erase.mp hy).1).1
    apply medium_sound (e:=e) a dx sy ux lt big _ pairs
    intro t ht ne nx ny
    exact lt_of_le_of_ne (bound _ ht ne nx).2 (fun eq => ny (a.inj ht sy eq))
  rcases he with hz | hd
  · apply low_sound a dx ux _ lo
    intro t ht nx
    obtain ⟨u,v⟩ := bound t ht (by rw [hz]; exact ht.2.2) nx
    exact ⟨u,v.trans tiny⟩
  exact huge_sound (e:=x) a hd.1 hd.2 (fun t ht nx ne =>
    (bound t ht ne nx).2.trans tiny) hi

end Cubic
