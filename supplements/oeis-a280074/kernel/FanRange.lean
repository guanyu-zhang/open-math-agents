import FanWork

namespace Fan
open Cubic BatchCube

def options (q : ℕ) := (odds.filter fun t => Nat.ble (t+1) q).reverse

theorem options_bound (q : ℕ) : boundedRest (options q) := by
  intro p hp
  rw [options,odds_eq,List.mem_reverse,List.mem_filter] at hp
  obtain ⟨i,hi,e⟩ := List.mem_range'.mp (List.mem_filter.mp hp.1).1
  omega

def initial (p q : ℕ) : Prop := safe [p,q] (options q)

def entries (l r : ℕ) : List ℕ :=
  if Nat.ble r 3001 then odds.filter (fun p => Nat.ble l p && Nat.ble (p+1) r)
  else mid l (r-l)

theorem entries_mem {l r p : ℕ} (low : 3 ≤ p) (up : p ≤ 529411) (pr : p.Prime)
    (edge : r ≤ 3001 ∨ 3001 ≤ l) (pl : l ≤ p) (pu : p < r) : p ∈ entries l r := by
  unfold entries
  split
  · rename_i h
    rw [Nat.ble_eq] at h
    rw [odds_eq,List.mem_filter,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
    exact ⟨in_small pr low (by omega),pl,pu⟩
  rename_i h
  rw [Nat.ble_eq] at h
  have hp := in_medium pr (by omega) (by omega)
  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-l,by omega,by omega⟩,(List.mem_filter.mp hp).2⟩

def area (q l r : ℕ) := ∀ p, 3 ≤ p → p ≤ 529411 → Nat.Prime p → l ≤ p → p < r → initial p q

def jobs (T : Tables) (q : ℕ) (rs : List ℕ) : List ℕ → List Work → Bool
  | [], [] => true
  | p::ps, w::ws => inspect T [p,q] rs 3 w && jobs T q rs ps ws
  | _, _ => false

theorem jobs_ok {T : Tables} {q : ℕ} {ps : List ℕ} (ht : ready T)
    (ws : List Work) (h : jobs T q (options q) ps ws = true) :
    ∀ p ∈ ps, initial p q := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    cases ws with
    | nil => simp [jobs] at h
    | cons w ws =>
      rw [jobs,Bool.and_eq_true] at h
      intro v hv
      rcases List.mem_cons.mp hv with rfl|m
      · exact inspect_ok (d:=3) ht rfl (by decide) (by decide) (options_bound q) h.1
      exact ih _ h.2 _ m

theorem section_ok {T : Tables} {q l r : ℕ} (ht : ready T) (edge : r ≤ 3001 ∨ 3001 ≤ l)
    (ws : List Work) (h : jobs T q (options q) (entries l r) ws = true) : area q l r :=
  fun p lo up pr pl pu => jobs_ok ht ws h p (entries_mem lo up pr edge pl pu)

theorem glue {q l m r : ℕ} (h : area q l m) (k : area q m r) : area q l r := by
  intro p lo up pr pl pu
  rcases lt_or_ge p m with hm|hm
  · exact h p lo up pr pl hm
  exact k p lo up pr hm pu

def fixed (q : ℕ) := area q (q+1) (8999999/q+1)

def all : Prop := ∀ q ∈ small, 17 ≤ q → fixed q

end Fan
