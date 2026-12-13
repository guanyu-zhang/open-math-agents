import FanPlate
import Mathlib.Data.Finset.Max

namespace Fan
open Cubic

/-- A tentative placement of the seven odd prime cubes. The function y
assigns their positions in the interval, and is injective on the list. -/
structure Trace (n z : ℕ) (y : ℕ → ℕ) (bases : List ℕ) : Prop where
  len : bases.length = 7
  nd : bases.Nodup
  pr : ∀ p ∈ bases, p.Prime
  lo : ∀ p ∈ bases, n ≤ y p
  up : ∀ p ∈ bases, y p ≤ n+7
  cube : ∀ p ∈ bases, p^3 ∣ y p
  inj : ∀ p ∈ bases, ∀ q ∈ bases, y p = y q → p=q
  cap : n+7 ≤ top
  lz : n ≤ z
  uz : z ≤ n+7
  phase : z%16=8
  hits : ∀ w, n ≤ w → w ≤ n+7 → w ≠ z → ∃ p ∈ bases, y p=w

def viable (ps bs : List ℕ) : Prop :=
  ∀ n z y, Trace n z y (ps++bs) → reject n = true

def safe (ps rs : List ℕ) : Prop :=
  ∀ bs : List ℕ, bs.Sublist rs → viable ps bs

theorem observe {n z : ℕ} {y : ℕ → ℕ} {ps bs rs : List ℕ}
    (a : Trace n z y (ps++bs)) (nonempty : ps ≠ [])
    (bounds : ∀ q ∈ rs, 3 ≤ q ∧ q ≤ 3000) (sub : bs.Sublist rs) :
    ∃ r t, Observation n z r ps rs t := by
  have mem (p : ℕ) (hp : p ∈ ps) : p ∈ ps++bs := List.mem_append.mpr (Or.inl hp)
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps nonempty
  obtain ⟨q,hq,mx⟩ := ps.toFinset.exists_max_image y ⟨p,List.mem_toFinset.mpr hp⟩
  let r := y q
  let t := fun p => r-y p
  have mq := List.mem_toFinset.mp hq
  have l : n ≤ r := a.lo _ (mem _ mq)
  have u : r ≤ n+7 := a.up _ (mem _ mq)
  have m (p : ℕ) (hp : p ∈ ps) : y p ≤ r := mx p (List.mem_toFinset.mpr hp)
  have nd := (List.nodup_append.mp a.nd).1
  have len := a.len
  rw [List.length_append] at len
  refine ⟨r,t,fun p hp => a.pr p (mem p hp),nd,by omega,?_,?_,?_,?_,l,u,a.lz,a.uz,
    a.phase,u.trans a.cap,bounds,?_⟩
  · intro p hp
    have h := Nat.modEq_zero_iff_dvd.mpr (a.cube p (mem _ hp))
    have eq := h.symm.add_left (t p)
    rwa [add_zero,show t p+y p=r from Nat.sub_add_cancel (m _ hp)] at eq
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    have := a.lo _ (mem _ hp)
    unfold t
    omega
  · apply nd.map_on
    intro p hp q hq e
    apply a.inj _ (mem _ hp) _ (mem _ hq)
    have := m _ hp
    have := m _ hq
    unfold t at e
    omega
  · exact List.mem_map.mpr ⟨q,mq,Nat.sub_self _⟩
  intro w lw uw ne
  obtain ⟨p,hp,eq⟩ := a.hits w lw uw ne
  rcases List.mem_append.mp hp with h|h
  · left
    have := m _ h
    exact ⟨t p,List.mem_map.mpr ⟨p,h,rfl⟩,by unfold t; omega⟩
  exact Or.inr ⟨p,sub.subset h,eq ▸ a.cube p hp⟩

theorem sealed_rows {bits : ℕ} {ps rs : List ℕ} {as : List Plate}
    (nonempty : ps ≠ []) (bounds : ∀ q ∈ rs, 3 ≤ q ∧ q ≤ 3000)
    (planes : covered as ps.length) (check : test as ps rs bits = true) : safe ps rs := by
  intro bs sub n z y a
  obtain ⟨r,t,o⟩ := observe a nonempty bounds sub
  exact test_ok o planes check

end Fan
