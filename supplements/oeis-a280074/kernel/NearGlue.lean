import NearCover

namespace Near
open Cubic

theorem horizontal {a b c d e : ℕ} (x : Area a b c d) (y : Area a b d e) : Area a b c e := by
  intro p hp pl pu q hq ql qu lt
  rcases lt_or_ge q d with h|h
  · exact x p hp pl pu q hq ql h lt
  exact y p hp pl pu q hq h qu lt

theorem vertical {a b c d e : ℕ} (x : Area a b d e) (y : Area b c d e) : Area a c d e := by
  intro p hp pl pu q hq ql qu lt
  rcases lt_or_ge p b with h|h
  · exact x p hp pl h q hq ql qu lt
  exact y p hp h pu q hq ql qu lt

def Good (p q : ℕ) := BigPair.validPair p q ∨ NearPair p q (BigPair.below (q+1))

def Strip (h e : ℕ) : Prop :=
  ∀ p ∈ medium, h ≤ p → p < e → ∀ q ∈ medium, q < p → Good p q

theorem lower {q : ℕ} (hq : q ∈ medium) : 3001 ≤ q := by
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp (List.mem_filter.mp hq).1
  omega

theorem near {a b : ℕ} (x : Area a b 3001 b) : Strip a b :=
  fun p hp pl pu q hq lt => Or.inr (x p hp pl pu q hq (lower hq) (lt.trans pu) lt)

theorem mixed {a b c : ℕ} (x : Area a b 3001 c) (y : BigPair.Area a b c b) : Strip a b := by
  intro p hp pl pu q hq lt
  rcases lt_or_ge q c with h|h
  · exact Or.inr (x p hp pl pu q hq (lower hq) h lt)
  exact Or.inl (y p hp pl pu q hq h (lt.trans pu) lt)

theorem far {a b : ℕ} (x : BigPair.Area a b 3001 b) : Strip a b :=
  fun p hp pl pu q hq lt => Or.inl (x p hp pl pu q hq (lower hq) (lt.trans pu) lt)

theorem combine {a b c : ℕ} (x : Strip a b) (y : Strip b c) : Strip a c := by
  intro p hp pl pu
  rcases lt_or_ge p b with h|h
  · exact x p hp pl h
  exact y p hp h pu

theorem fromStrip (s : Strip 3001 1200001) : ∀ p ∈ medium, ∀ q ∈ medium, q < p → Good p q := by
  intro p hp
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp (List.mem_filter.mp hp).1
  exact s p hp (by omega) (by omega)

end Near
