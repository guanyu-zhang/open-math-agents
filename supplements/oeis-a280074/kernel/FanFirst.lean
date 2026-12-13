import FanFast
import FanForge

namespace Fan.Count
open Cubic BatchCube

def row (p q : ℕ) : List ℕ → ℕ → Bool
  | v::w::x::y::z::zs, data =>
    trial list3 [p,q,v] (w::x::y::z::zs) data &&
      row p q (w::x::y::z::zs) (Nat.div data stride)
  | _, _ => true

theorem row_ok {p q data : ℕ} {rs : List ℕ}
    (bds : boundedRest rs) (lim : rs.length ≤ 512)
    (pass : row p q rs data = true) : safe [p,q] rs := by
  induction rs generalizing data with
  | nil => exact enough (by simp)
  | cons v rs ih =>
    have bd : boundedRest rs := fun t h => bds t (List.mem_cons_of_mem _ h)
    rw [List.length_cons] at lim
    by_cases h : rs.length < 4
    · exact enough (by simp; omega)
    have hh : trial list3 [p,q,v] rs data = true ∧ row p q rs (data/stride) = true := by
      match rs with
      | w::x::y::z::zs =>
        rw [row,Bool.and_eq_true] at pass
        exact pass
      | [] | [_] | [_,_] | [_,_,_] => simp at h
    exact stitch (triple bd (by omega) hh.1) (ih bd (by omega) hh.2)

def batch (q : ℕ) (rs : List ℕ) : List ℕ → List ℕ → Bool
  | [],[] => true
  | p::ps,c::cs => row p q rs c && batch q rs ps cs
  | _,_ => false

theorem batch_ok {q : ℕ} {ps : List ℕ}
    (ws : List ℕ) (h : batch q (options q) ps ws = true) :
    ∀ p ∈ ps, initial p q := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    cases ws with
    | nil => simp [batch] at h
    | cons w ws =>
      rw [batch,Bool.and_eq_true] at h
      intro v hv
      rcases List.mem_cons.mp hv with rfl|m
      · apply row_ok (options_bound q) _ h.1
        rw [options,odds_eq,List.length_reverse]
        exact (List.length_filter_le ..).trans small_len
      exact ih _ h.2 _ m

theorem zone {q l r : ℕ} (edge : r ≤ 3001 ∨ 3001 ≤ l)
    (ws : List ℕ) (h : batch q (options q) (entries l r) ws = true) : area q l r :=
  fun p lo up pr pl pu => batch_ok ws h p (entries_mem lo up pr edge pl pu)

open Lean Elab Term in
elab "tripleRows " q:num l:num r:num : term => do
  let ps := entries l.getNat r.getNat
  let rs := options q.getNat
  let vals := ps.map fun p => Forge.stack [p,q.getNat] 3 (rs.take (rs.length-4))
  return toExpr vals

end Fan.Count
