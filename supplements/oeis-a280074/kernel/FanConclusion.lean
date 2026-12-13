import FanRange
import SecondLink

namespace Fan
open Cubic BatchCube

theorem options_unique (q : ℕ) : (options q).Nodup := by
  have nd : small.Nodup := small_order.imp (fun h => Nat.ne_of_lt h)
  rw [options,odds_eq]
  exact (nd.filter _).reverse.imp (fun h => Ne.symm h)

theorem finish (checked : Fan.all) : Cubic.finalCase := by
  intro n z g x y h
  let a := h.toAssignment
  have px := a.assigned x h.first
  have py := a.assigned y h.second
  have good : initial (g x) (g y) := by
    apply checked _ (in_small py.prime py.low h.max₂) h.min₂ _ px.low h.max₁ px.prime h.order
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le py.prime.pos).mpr (Nat.le_of_lt_succ h.product))
  let s := ((sites n z).erase x).erase y
  have low (p : ℕ) (hp : p ∈ s.image g) : p < g y ∧ p ∈ small := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ny,m⟩ := Finset.mem_erase.mp ht
    obtain ⟨nx,nt⟩ := Finset.mem_erase.mp m
    have st := in_sites.mp nt
    have b := a.assigned t st
    have le := h.rest t st nx
    exact ⟨lt_of_le_of_ne le (fun he => ny (a.inj st h.second he)),
      in_small b.prime b.low (le.trans h.max₂)⟩
  have subm (p : ℕ) (hp : p ∈ s.image g) : p ∈ options (g y) := by
    rw [options,odds_eq,List.mem_reverse,List.mem_filter,Nat.ble_eq]
    exact ⟨(low _ hp).2,(low _ hp).1⟩
  obtain ⟨bs,sub,nd,_,mem⟩ := keep (options_unique (g y)) subm
  let ps := [g x,g y]++bs
  have uniq : ps.Nodup := by
    have out (q : ℕ) (l : g y ≤ q) : q ∉ bs := fun m => (not_lt_of_ge l) (low q ((mem _).mp m)).1
    exact List.nodup_cons.mpr ⟨by simp [ne_of_gt h.order,out _ h.order.le],
      List.nodup_cons.mpr ⟨out _ le_rfl,nd⟩⟩
  have placed (p : ℕ) : p ∈ ps ↔ ∃ t, site n z t ∧ g t=p := by
    simp only [ps,List.cons_append,List.nil_append,List.mem_cons,mem]
    constructor
    · rintro (rfl|rfl|m)
      · exact ⟨x,h.first,rfl⟩
      · exact ⟨y,h.second,rfl⟩
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp m
      exact ⟨t,in_sites.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2,rfl⟩
    rintro ⟨t,ht,rfl⟩
    by_cases ex : t=x
    · exact Or.inl (congrArg g ex)
    by_cases ey : t=y
    · exact Or.inr (Or.inl (congrArg g ey))
    exact Or.inr (Or.inr (Finset.mem_image_of_mem g
      (Finset.mem_erase.mpr ⟨ey,Finset.mem_erase.mpr ⟨ex,in_sites.mpr ht⟩⟩)))
  have len : ps.length=7 := by
    have eq : ps.toFinset = (sites n z).image g := by
      ext p
      simp only [List.mem_toFinset,placed,Finset.mem_image,in_sites]
    rw [← List.toFinset_card_of_nodup uniq,eq,Finset.card_image_of_injOn
      (fun u hu w hw e => a.inj (in_sites.mp hu) (in_sites.mp hw) e),seven a.toNecessary]
  choose! f hf using fun p => (placed p).mp
  have base (p : ℕ) (hp : p ∈ ps) : Base (f p) p := by
    have c := a.assigned (f p) (hf p hp).1
    rwa [(hf p hp).2] at c
  apply a.toNecessary.accepted
  apply good _ sub n z f
  refine ⟨len,uniq,fun p m => (base p m).prime,fun p m => (hf p m).1.1,
    fun p m => (hf p m).1.2.1,fun p m => (base p m).cube,?_,a.cap,a.lower,a.upper,a.phase,?_⟩
  · intro p hp q hq e
    exact (hf p hp).2.symm.trans ((congrArg g e).trans (hf q hq).2)
  intro t lt ut ne
  have st : site n z t := ⟨lt,ut,ne⟩
  have mt := (placed _).mpr ⟨t,st,rfl⟩
  exact ⟨_,mt,a.inj (hf _ mt).1 st (hf _ mt).2⟩

end Fan
