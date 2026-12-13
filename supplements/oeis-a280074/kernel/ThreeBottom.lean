import ThreeStructure
import ThreeTable

namespace Cubic

def smaller (p : ℕ) : List ℕ :=
  if Nat.ble 3001 p then small.reverse else small.reverse.filter (fun q => q < p)

theorem smaller_unique (p : ℕ) : (smaller p).Nodup := by
  have nd : small.Nodup := small_order.imp (fun h => Nat.ne_of_lt h)
  have ndRev : small.reverse.Nodup := nd.reverse.imp (fun h => Ne.symm h)
  unfold smaller
  split
  · exact ndRev
  exact ndRev.filter _

theorem in_smaller {p q : ℕ} (hq : q ∈ small) (l : q < p) : q ∈ smaller p := by
  have h := List.mem_reverse.mpr hq
  unfold smaller
  split
  · exact h
  exact List.mem_filter.mpr ⟨h,decide_eq_true l⟩

theorem keep {s : Finset ℕ} {xs : List ℕ} (nd : xs.Nodup) (le : ∀ p ∈ s, p ∈ xs) :
    ∃ bs : List ℕ, bs.Sublist xs ∧ bs.Nodup ∧ bs.length = s.card ∧ (∀ p, p ∈ bs ↔ p ∈ s) := by
  let bs := xs.filter (fun p => decide (p ∈ s))
  have nd' : bs.Nodup := nd.filter _
  have good (p : ℕ) : p ∈ bs ↔ p ∈ s := by
    simp only [bs,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨le p h,h⟩⟩
  have eq : bs.toFinset = s := Finset.ext fun p => by rw [List.mem_toFinset,good]
  exact ⟨bs,List.filter_sublist,nd',by rw [← List.toFinset_card_of_nodup nd',eq],good⟩

theorem anchorBit {y x : ℕ} (le : y ≤ x+7) :
    (128 : ℕ).testBit (x+7-y) = true ↔ y=x := by
  change (1 <<< 7 : ℕ).testBit (x+7-y) = true ↔ y=x
  rw [bit]
  omega

theorem low_sound {n z x : ℕ} {g : ℕ → ℕ}
    (a : Assignment n z g) (hx : site n z x) (cap : g x ≤ 1200000)
    (rest : ∀ y, site n z y → y ≠ x → g y < g x ∧ g y ≤ 3000)
    (checked : (small ++ medium).all low = true) : False := by
  have ax := a.assigned _ hx
  have mem : g x ∈ small ++ medium := by
    rw [List.mem_append]
    rcases le_or_gt (g x) 3000 with l|l
    · exact Or.inl (in_small ax.prime ax.low l)
    exact Or.inr (in_medium ax.prime l cap)
  let s := (sites n z).erase x
  have every (y : ℕ) (h : y ∈ s) : site n z y := in_sites.mp (Finset.mem_erase.mp h).2
  have inj : Set.InjOn g s :=
    fun y hy w hw h => a.inj (every y hy) (every w hw) h
  have six : (s.image g).card = 6 := by
    rw [Finset.card_image_of_injOn inj]
    unfold s
    rw [Finset.card_erase_of_mem (in_sites.mpr hx),seven a.toNecessary]
  have le (p : ℕ) (hp : p ∈ s.image g) : p ∈ smaller (g x) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hp
    have ay := a.assigned _ (every _ hy)
    obtain ⟨lt,sm⟩ := rest _ (every _ hy) (Finset.mem_erase.mp hy).1
    exact in_smaller (in_small ay.prime ay.low sm) lt
  obtain ⟨bs,sub,nd,len,memb⟩ := keep (smaller_unique (g x)) le
  rw [six] at len
  obtain ⟨lx,ux,_⟩ := hx
  have pend : pending n z (x+7) 128 g bs := by
    constructor
    · intro y hy hm
      have ay := a.assigned _ hy
      have ne : y ≠ x := by
        rw [← Bool.not_eq_true,anchorBit (by have := hy.2.1; omega)] at hm
        exact hm
      refine ⟨(memb _).mpr (Finset.mem_image_of_mem _ ?_),ay.low,ay.cube⟩
      exact Finset.mem_erase.mpr ⟨ne,in_sites.mpr hy⟩
    intro p hp
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp ((memb _).mp hp)
    have sy := every _ hy
    have b := sy.2.1
    refine ⟨y,sy,?_,eq⟩
    rw [← Bool.not_eq_true,anchorBit (by omega)]
    exact (Finset.mem_erase.mp hy).1
  have test := List.all_eq_true.mp checked _ mem
  change walk 6 (smaller (g x)) 0 (g x*g x*g x) 7 7 128 = true at test
  rw [← len] at test
  have capx : x ≤ top := ux.trans a.cap
  obtain ⟨i,hi⟩ := ax.cube
  have hxi : 0+g x*g x*g x*i=x := by rw [zero_add,← show (g x)^3=g x*g x*g x by ring,← hi]
  have hs : 0 < g x*g x*g x := Nat.mul_pos (Nat.mul_pos ax.prime.pos ax.prime.pos) ax.prime.pos
  apply a.toNecessary.accepted
  exact walk_sound (i:=i) test hs (by rw [hxi]; exact capx) (by rw [hxi]; exact lx)
    (by rw [hxi]; exact ux) a.lower a.upper a.phase (by rw [hxi]; omega)
    (by rw [hxi]; exact pend) sub nd

end Cubic
