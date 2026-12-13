import VectorProof
import NearSearch
namespace Near
open BatchCube Cubic
theorem review_ok {ps : List ℕ} {d i v y : ℕ} (le : i < 2^d) (flag : digit v i ≠ 0)
    (test : review ps d v y = true) : Cubic.localCheck true ps (digit y i) 128 = true := by
  have nv : v ≠ 0 := fun h => flag (by simp [h,digit])
  induction d generalizing i v y with
  | zero =>
    have hi : i = 0 := by simp at le; omega
    simp only [review,Bool.or_eq_true,Nat.beq_eq,nv,false_or] at test
    rw [hi,digit,pow_zero,Nat.div_one]
    exact test
  | succ d ih =>
    simp only [review,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true,nv,false_or] at test
    change review ps d (v % stride^(2^d)) (y % stride^(2^d)) = true ∧
      review ps d (v / stride^(2^d)) (y / stride^(2^d)) = true at test
    rw [pow_succ] at le
    by_cases h : i < 2^d
    · have hh : digit (v % stride^(2^d)) i ≠ 0 := (digit_mod _ h).symm ▸ flag
      have a := ih h hh test.1 (fun r => hh (by simp [r,digit]))
      rwa [digit_mod _ h] at a
    have hh : digit (v / stride^(2^d)) (i-2^d) ≠ 0 := by
      rw [digit_div, Nat.add_sub_of_le (by omega : 2^d ≤ i)]
      exact flag
    have a := ih (by omega : i-2^d < 2^d) hh test.2 (fun r => hh (by simp [r,digit]))
    rwa [digit_div,Nat.add_sub_of_le (by omega : 2^d ≤ i)] at a

theorem vote_hit {i k : ℕ} {f : ℕ → ℕ} (hi : i < k) (h : ∀ t < k, f t < err)
    {ps : List ℕ} (low : ∀ q ∈ ps, 3 ≤ q) (len : ps.length ≤ 8192)
    (enough : 5*b ≤ score (f i) ps) :
    digit (votes (unitVec k) (vec k f) ps) i ≠ 0 := by
  have bound (y : ℕ) : score y ps ≤ 8192*b :=
    (score_bound y ps).trans (Nat.mul_le_mul_right _ len)
  have bd : bounded k (fun j => 8187*b+score (f j) ps) := by
    intro j _
    have hb := bound (f j)
    change 8187*b+score (f j) ps < stride
    unfold b stride at *
    omega
  have hm : bounded k (fun _ => 8192*b) := fun _ _ => by change 8192*b < stride; decide
  change digit ((8187*b*unitVec k+total (unitVec k) (vec k f) ps) &&& (8192*b*unitVec k)) i ≠ 0
  rw [total_eq h low,broadcast,broadcast,vec_add,vec_and bd hm]
  rw [vec_digit (fun _ _ => Nat.and_le_right.trans_lt (by decide : 8192*b < stride)) hi]
  have hb := bound (f i)
  have lo : 2^125 ≤ 8187*b+score (f i) ps := by unfold b at *; omega
  have up : 8187*b+score (f i) ps < 2^(125+1) := by unfold b at *; omega
  rw [show 8192*b=2^125 by decide,highBit lo up]
  decide

theorem linear_eq (ps : List ℕ) :
    encode ps = vec ps.length (fetch ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p+stride*encode ps = vec (ps.length+1) _
    rw [ih,vec]
    rfl

theorem single_ok {ps xs : List ℕ}
    (low : ∀ p ∈ ps, 3 ≤ p) (len : ps.length ≤ 8192)
    (bound : ∀ y ∈ xs, y < err)
    (ok : single ps xs = true) {y : ℕ} (hy : y ∈ xs) :
    localCheck true ps y 128 = true := by
  obtain ⟨i,hi,eq⟩ := fetch_index hy
  have bd : ∀ j < xs.length, fetch xs j < err := fun j hj => bound _ (fetch_mem hj)
  have full : bounded xs.length (fetch xs) :=
    fun j hj => (bd _ hj).trans (by decide : err < stride)
  rw [← eq]
  rcases lt_or_ge (score (fetch xs i) ps) (5*b) with a|a
  · exact quick (bd i hi) low a
  have hit := vote_hit hi bd low len a
  change (Nat.ble xs.length 8192 &&
    review ps 13 (votes (unitVec xs.length) (encode xs) ps) (encode xs)) = true at ok
  rw [linear_eq,Bool.and_eq_true,Nat.ble_eq] at ok
  have res := review_ok (show i < 2^13 from hi.trans_le ok.1) hit ok.2
  rwa [vec_digit full hi] at res

theorem every {ps xs : List ℕ} {k : ℕ}
    (low : ∀ p ∈ ps, 3 ≤ p) (len : ps.length ≤ 8192)
    (bound : ∀ y ∈ xs, y < err)
    (ok : allBatches ps k xs = true) {y : ℕ} (hy : y ∈ xs) :
    localCheck true ps y 128 = true := by
  have no (v : List ℕ) (h : y ∈ v) : v.isEmpty ≠ true := by
    cases v with
    | nil => exact (List.not_mem_nil h).elim
    | cons a as => intro e; cases e
  induction k generalizing xs with
  | zero =>
    rw [allBatches] at ok
    exact (no _ hy ok).elim
  | succ k ih =>
    rw [allBatches,Bool.or_eq_true,Bool.and_eq_true] at ok
    have test := ok.resolve_left (no _ hy)
    have both : y ∈ xs.take 1024 ++ xs.drop 1024 := by rwa [List.take_append_drop]
    rcases List.mem_append.mp both with a|a
    · exact single_ok low len (fun t ht => bound _ (List.mem_of_mem_take ht)) test.1 a
    exact ih (fun t ht => bound _ (List.mem_of_mem_drop ht)) test.2 a

end Near
