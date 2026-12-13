import MediumLink
import SecondCover

namespace Cubic

theorem six_bases {n z x b : ℕ} {g : ℕ → ℕ}
    (a : Assignment n z g) (hx : site n z x)
    (rest : ∀ t, site n z t → t ≠ x → g t ≤ b) : 17 ≤ b := by
  by_contra! small
  let s := (sites n z).erase x
  have every (y : ℕ) (h : y ∈ s) : site n z y := in_sites.mp (Finset.mem_erase.mp h).2
  have inj : Set.InjOn g s := fun y hy w hw h => a.inj (every _ hy) (every _ hw) h
  have six : (s.image g).card = 6 := by
    rw [Finset.card_image_of_injOn inj]
    unfold s
    rw [Finset.card_erase_of_mem (in_sites.mpr hx),seven a.toNecessary]
  have sub : s.image g ⊆ ({3,5,7,11,13} : Finset ℕ) := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    have st := every t ht
    have h := a.assigned t st
    have lt := (rest t st (Finset.mem_erase.mp ht).1).trans_lt small
    exact (show ∀ q < 17, Nat.Prime q → 3 ≤ q → q ∈ ({3,5,7,11,13} : Finset ℕ)
      from by decide +kernel) _ lt h.prime h.low
  have := Finset.card_le_card sub
  rw [six,show ({3,5,7,11,13} : Finset ℕ).card=5 by decide] at this
  omega

structure Focus (n z : ℕ) (g : ℕ → ℕ) (x y : ℕ) : Prop extends Assignment n z g where
  first : site n z x
  second : site n z y
  order : g y < g x
  max₁ : g x ≤ 529411
  min₂ : 17 ≤ g y
  max₂ : g y ≤ 3000
  product : g x * g y < 9000000
  rest : ∀ t, site n z t → t ≠ x → g t ≤ g y

def finalCase := ∀ n z g x y, Focus n z g x y → False

theorem after_second {n z x y : ℕ} {g : ℕ → ℕ}
    (a : Assignment n z g) (hx : site n z x) (hy : site n z y)
    (lt : g y < g x) (cap : g x ≤ 1200000) (tiny : g y ≤ 3000)
    (rest : ∀ t, site n z t → t ≠ x → g t ≤ g y)
    (checked : ∀ p ∈ medium, ∀ q ∈ small, 9000000 ≤ p*q → Second.Good p q)
    (done : finalCase) : False := by
  rcases lt_or_ge (g x*g y) 9000000 with h|h
  · have lo := six_bases a hx rest
    have lb := Nat.mul_le_mul_left (g x) lo
    exact done n z g x y ⟨a,hx,hy,lt,by omega,lo,tiny,h,rest⟩
  have lg : 3000 < g x := by
    by_contra! c
    have := Nat.mul_le_mul c (by omega : g y ≤ 2999)
    omega
  have px := a.assigned x hx
  have py := a.assigned y hy
  have ym := in_small py.prime py.low tiny
  have test := checked _ (in_medium px.prime lg cap) _ ym h
  obtain ⟨lx,ux,_⟩ := hx
  obtain ⟨ly,uy,_⟩ := hy
  have ne : y ≠ x := fun e => lt.ne (congrArg g e)
  have chk := test x y px.cube py.cube (ux.trans a.cap) (Ne.symm ne) (by omega) (by omega)
  apply a.toNecessary.accepted
  refine detects (e:=0) (by omega) (by omega) a.lower a.upper a.phase ?_ chk
  intro t l u nz _
  by_cases eq : t=x
  · exact Or.inl ((anchorBit (by omega)).mpr eq)
  have st : site n z t := ⟨l,u,nz⟩
  have pt := a.assigned t st
  have qt := rest _ st eq
  refine Or.inr ⟨g t,?_,pt.low,pt.cube⟩
  rw [Second.upTo,BatchCube.odds_eq,List.mem_filter,Nat.ble_eq]
  exact ⟨in_small pt.prime pt.low (qt.trans tiny),qt⟩

/-- Remove the exceptional position, if any. Of the remaining positions,
choose the largest two bases. This is exhaustive even when there is more
than one suitable prime per integer. -/
theorem split_final {n z : ℕ} {g : ℕ → ℕ}
    (a : Assignment n z g) (cert : MidCube.certifiedRows MidCube.coeffs)
    (hi : giants.all huge = true) (pairs : ∀ p ∈ medium, ∀ q ∈ medium, q < p → Near.Good p q)
    (checked : ∀ p ∈ medium, ∀ q ∈ small, 9000000 ≤ p*q → Second.Good p q)
    (done : finalCase) : False := by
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
  · have lt := (bound y sy (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      (Finset.mem_erase.mp hy).1).1
    apply after_second a dx sy lt ux tiny _ checked done
    intro t ht nx
    exact (bound t ht (by rw [hz]; exact ht.2.2) nx).2
  exact huge_sound (e:=x) a hd.1 hd.2 (fun t ht nx ne =>
    (bound t ht ne nx).2.trans tiny) hi

end Cubic
