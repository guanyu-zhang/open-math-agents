import HighSummary
import Mathlib.Tactic.Ring

namespace BigPair

theorem encode_join (xs ys : List ℕ) :
    encode (xs++ys) = encode xs + radix^xs.length * encode ys := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons]
    change x+radix*encode (xs++ys) = x+radix*encode xs + radix^(xs.length+1)*encode ys
    rw [ih,pow_succ]
    ring

theorem mergePrefix {k j h w t z y : ℕ} (a : Prefix k h w z) (b : Prefix j (h+w) t y) :
    Prefix (k+j) h (w+t) (z+radix^k*y) := by
  have eq : columns h (w+t) = columns h w ++ columns (h+w) t := by
    unfold columns
    rw [← List.range'_append_1,List.filter_append]
  unfold Prefix at *
  dsimp only at *
  rw [eq,List.length_append,encode_join,a.1,a.2,b.1,b.2]
  exact ⟨rfl,rfl⟩

end BigPair
