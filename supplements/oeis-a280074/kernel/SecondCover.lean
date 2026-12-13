import SecondPair
import HighCover

namespace Second
open BatchCube Cubic BigPair

def upTo (q : ℕ) := odds.filter (fun t => Nat.ble t q)

def subset (l r : ℕ) := odds.filter (fun q => Nat.ble l q && Nat.ble (q+1) r)

def checkRows (ps : List ℕ) : List ℕ → List ℕ → Bool
  | [],[] => true
  | q::qs,c::cs => Near.run (upTo q) ps q c && checkRows ps qs cs
  | _,_ => false

def rows (ps qs : List ℕ) : Prop :=
  ∀ q ∈ qs, ∃ c, Near.run (upTo q) ps q c = true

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

def Good (p q : ℕ) := Near.NearPair p q (upTo q)

def Rect (a b l r : ℕ) : Prop :=
  ∀ p ∈ medium, a ≤ p → p < b → ∀ q ∈ small, l ≤ q → q < r → q < p → 9000000 ≤ p*q → Good p q

theorem check_area {ps qs : List ℕ} {a n l r : ℕ}
    (hp : columns a n = ps) (hq : subset l r = qs)
    (vc : rows ps qs) : Rect a (a+n) l r := by
  intro p pm pl pu q qm ql qu lt prod
  have mp := cutout pm pl pu
  rw [hp] at mp
  have mq : q ∈ subset l r := by
    rw [subset,odds_eq,List.mem_filter,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
    exact ⟨qm,ql,qu⟩
  rw [hq] at mq
  obtain ⟨c,test⟩ := vc q mq
  apply run_sound test (small_lo q qm) mp lt prod
  · intro v hv
    rw [upTo,odds_eq] at hv
    exact small_lo v (List.mem_filter.mp hv).1
  · rw [upTo,odds_eq]
    exact (List.length_filter_le ..).trans (small_len.trans (by decide))

theorem horizontal {a b c d e : ℕ} (x : Rect a b c d) (y : Rect a b d e) :
    Rect a b c e := by
  intro p hp pl pu q hq ql qu
  rcases lt_or_ge q d with h|h
  · exact x p hp pl pu q hq ql h
  exact y p hp pl pu q hq h qu

theorem vertical {a b c d e : ℕ} (x : Rect a b d e) (y : Rect b c d e) :
    Rect a c d e := by
  intro p hp pl pu
  rcases lt_or_ge p b with h|h
  · exact x p hp pl h
  exact y p hp h pu

theorem empty {a b l r : ℕ} (h : (b-1)*(r-1) < 9000000) : Rect a b l r := by
  intro p _ _ pu q _ _ qu _ prod
  exact (Nat.not_lt_of_ge prod ((Nat.mul_le_mul (by omega : p ≤ b-1)
    (by omega : q ≤ r-1)).trans_lt h)).elim

theorem finished (x : Rect 3001 1200001 3 3001) :
    ∀ p ∈ medium, ∀ q ∈ small, 9000000 ≤ p*q → Good p q := by
  intro p hp q hq
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp (List.mem_filter.mp hp).1
  obtain ⟨j,hj,eq'⟩ := List.mem_range'.mp (List.mem_filter.mp hq).1
  exact x p hp (by omega) (by omega) q hq (by omega) (by omega) (by omega)

end Second
