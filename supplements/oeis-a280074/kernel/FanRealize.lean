import FanLeaves
import FanFirst

namespace Fan
open BatchCube Cubic

def bin (i : ℕ) : List ℕ := (odds.take i).reverse

theorem bin_bd (i : ℕ) : boundedRest (bin i) := by
  intro p hp
  rw [bin,odds_eq,List.mem_reverse] at hp
  obtain ⟨j,hj,e⟩ := List.mem_range'.mp (List.mem_filter.mp (List.mem_of_mem_take hp)).1
  omega

theorem closed {ps : List ℕ} {i : ℕ} (li : ps.length + i < 7) :
    safe ps (bin i) := by
  apply enough
  rw [bin,List.length_reverse,List.length_take]
  omega

/-- A prime forced into the next position, or discarded. -/
theorem move {ps : List ℕ} {i p : ℕ} (eq : bin (i+1) = p::bin i)
    (picked : safe (ps++[p]) (bin i)) (rest : safe ps (bin i)) :
    safe ps (bin (i+1)) := by
  rw [eq]
  exact stitch picked rest

theorem jump {ps : List ℕ} {i n : ℕ} (lim : i ≤ odds.length)
    (run : splitCases ps (bin i) n) (rest : safe ps (bin (i-n))) :
    safe ps (bin i) := by
  apply pending run
  have eq : (bin i).drop n = bin (i-n) := by
    rw [bin,bin,List.drop_reverse,List.length_take,List.take_take]
    rw [min_eq_left lim,min_eq_left (Nat.sub_le _ _)]
  rwa [eq]

theorem byIndex {q p i : ℕ} (matchQ : options q = bin i) (ok : safe [p,q] (bin i)) :
    initial p q := by unfold initial; rwa [matchQ]

theorem byEntry {q p l r : ℕ} (edge : r ≤ 3001 ∨ 3001 ≤ l)
    (matchP : entries l r = [p]) (ok : initial p q) : area q l r := by
  intro t h1 h2 hp l1 r1
  have e := entries_mem h1 h2 hp edge l1 r1
  rw [matchP,List.mem_singleton] at e
  rwa [e]

namespace Forge
open Lean Elab Term

def numbers : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,v => (v%1000000)::numbers n (v/1000000)

elab "rowScript " d:num x:num k:num : term => do
  let ps := numbers d.getNat x.getNat
  let rs := bin k.getNat
  return row 7800000 (k.getNat+1) ps rs

elab "rowBits " d:num x:num k:num n:num : term => do
  let ps := numbers d.getNat x.getNat
  let rs := bin k.getNat
  return mkNatLit (stack ps (d.getNat+1) (rs.take n.getNat))

end Forge
end Fan
