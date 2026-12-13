import FanTables
import FanForge

namespace Fan
open Cubic BatchCube

/-- For large tables certify contiguous sets of columns independently. -/
def rangeSafe (ps rs : List ℕ) (as : List Plate) : Prop :=
  ∀ a ∈ as, ∀ n z r t, Observation n z r ps rs t → fits a (ps.map t) → reject n = true

theorem piece {ps rs : List ℕ} {as : List Plate} (bits : ℕ)
    (check : test as ps rs bits = true) : rangeSafe ps rs as := by
  intro a ha n z r t o f
  unfold test at check
  simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at check
  have h : ps.prod^3+1 ≤ 2^107+1 := check.1.1
  exact run_ok o f (by omega) check.1.2 (check.2 a ha)

theorem merge {ps rs : List ℕ} {as bs : List Plate}
    (a : rangeSafe ps rs as) (b : rangeSafe ps rs bs) : rangeSafe ps rs (as++bs) :=
  fun t ht => (List.mem_append.mp ht).elim (a t) (b t)

theorem finish_parts {ps rs : List ℕ}
    (b : boundedRest rs) (le : 3 ≤ ps.length) (u : ps.length ≤ 7)
    (s : rangeSafe ps rs (decks ps.length)) : safe ps rs := by
  intro bs sub n z y a
  have ne : ps ≠ [] := fun e => by rw [e] at le; contradiction
  obtain ⟨r,t,o⟩ := observe a ne b sub
  obtain ⟨c,hc,hf⟩ := assembled _ le u _ (List.length_map ..) o.off o.zero o.span
  exact s c hc n z r t o hf

def splitCases (ps rs : List ℕ) (n : ℕ) := safe ps (rs.drop n) → safe ps rs

theorem start {ps rs : List ℕ} {n : ℕ} (bd : boundedRest rs)
    (le : 2 ≤ ps.length) (u : ps.length ≤ 6) (data : ℕ)
    (h : sweepRows decks ps (ps.length+1) n rs data = true) :
    splitCases ps rs n := by
  intro t
  exact sweep_ok assembled rfl (by omega) (by omega) bd h t

theorem pending {ps rs : List ℕ} {n : ℕ} (b : splitCases ps rs n)
    (h : safe ps (rs.drop n)) : safe ps rs := b h

theorem nested {ps rs : List ℕ} (bd : boundedRest rs)
    (le : 2 ≤ ps.length) (u : ps.length ≤ 6) (w : Work)
    (h : inspect decks ps rs (ps.length+1) w = true) : safe ps rs :=
  inspect_ok assembled rfl (by omega) (by omega) bd h

theorem done_pair {q p : ℕ} (h : safe [p,q] (options q)) : initial p q := h

theorem one_pair {q p : ℕ} (h : initial p q) : area q p (p+1) := by
  intro t _ _ _ l u
  rwa [show t=p by omega]

end Fan
