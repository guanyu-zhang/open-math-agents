import ShortColumns
import NearSearch

namespace Near
open Cubic BigPair

def checkRows (ps : List ℕ) : List ℕ → List ℕ → Bool
  | [],[] => true
  | q::qs,c::cs => run (below (q+1)) ps q c && checkRows ps qs cs
  | _,_ => false

def rows (ps qs : List ℕ) : Prop :=
  ∀ q ∈ qs, ∃ c, run (below (q+1)) ps q c = true

theorem ofRows {ps qs : List ℕ} (cs : List ℕ) (h : checkRows ps qs cs = true) : rows ps qs := by
  induction qs generalizing cs with
  | nil => simp [rows]
  | cons q qs ih =>
    cases cs with
    | nil => simp [checkRows] at h
    | cons c cs =>
      rw [checkRows,Bool.and_eq_true] at h
      intro r hr
      rcases List.mem_cons.mp hr with rfl|h'
      · exact ⟨_,h.1⟩
      exact ih _ h.2 _ h'

theorem glue {ps left right : List ℕ} (a : rows ps left) (b : rows ps right) :
    rows ps (left ++ right) :=
  fun q h => (List.mem_append.mp h).elim (a q) (b q)

def covered (ps qs : List ℕ) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ qs, q < p → ∃ xs : List ℕ, p ∈ xs ∧
    ∃ c, run (below (q+1)) xs q c = true

theorem asCover {ps qs : List ℕ} (h : rows ps qs) : covered ps qs :=
  fun _ hp q hq _ => ⟨ps,hp,h q hq⟩

theorem combineX {ps rs qs : List ℕ} (a : covered ps qs) (b : covered rs qs) :
    covered (ps ++ rs) qs :=
  fun p hp => (List.mem_append.mp hp).elim (a p) (b p)

theorem combineY {ps qs rs : List ℕ} (a : covered ps qs) (b : covered ps rs) :
    covered ps (qs ++ rs) :=
  fun p hp q hq => (List.mem_append.mp hq).elim (a p hp q) (b p hp q)

end Near
