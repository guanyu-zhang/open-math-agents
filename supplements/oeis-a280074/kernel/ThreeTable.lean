import ThreePair

namespace Cubic

theorem fact_prod (k : ℕ) : (List.range' 1 k).prod = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← List.range'_append_1,List.prod_append,ih,Nat.factorial_succ]
    simp [List.range'_succ,add_comm,mul_comm]

theorem range_up (a b : ℕ) : (List.range' a b).Pairwise (· < ·) := by
  induction b generalizing a with
  | zero => exact .nil
  | succ b ih =>
    rw [List.range'_succ,List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro t ht
    obtain ⟨j,_,eq⟩ := List.mem_range'.mp ht
    omega

theorem small_order : small.Pairwise (· < ·) := (range_up 3 2998).filter _

theorem in_small {p : ℕ} (h : p.Prime) (l : 3 ≤ p) (u : p ≤ 3000) : p ∈ small := by
  refine List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-3,by omega,by omega⟩,?_⟩
  split
  · rename_i hp
    rw [List.contains_iff_mem]
    have ha : ∀ q < 56, Nat.Prime q → 3 ≤ q →
        q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53] : List ℕ) := by decide +kernel
    exact ha p (by omega) h l
  · rename_i hp
    rw [beq_iff_eq]
    change Nat.gcd p (Nat.factorial 55) = 1
    exact h.coprime_factorial_of_lt (by omega)

def medium : List ℕ := mid 3001 1197000

def giants : List ℕ := giant 1200001 9720852

theorem mid_order (a b : ℕ) : (mid a b).Pairwise (· < ·) := by
  unfold mid
  exact (range_up a b).filter _

theorem med_order : medium.Pairwise (· < ·) := mid_order 3001 1197000

theorem in_medium {p : ℕ} (h : p.Prime) (l : 3000 < p) (u : p ≤ 1200000) :
    p ∈ medium := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'.mpr ⟨p-3001,by omega,by omega⟩,?_⟩
  rw [Nat.beq_eq,fact_prod]
  exact h.coprime_factorial_of_lt (by omega)

theorem in_giants {p : ℕ} (h : p.Prime) (l : 1200000 < p) (u : p ≤ 10920852) :
    p ∈ giants := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'.mpr ⟨p-1200001,by omega,by omega⟩,?_⟩
  rw [Nat.beq_eq,fact_prod]
  exact h.coprime_factorial_of_lt (by omega)

theorem before {q p P lim : ℕ} {ms xs : List ℕ} (ord : ms.Pairwise (· < ·))
    (hq : q ∈ ms) (lt : q < p) (h : largeTail p P lim ms xs = true) :
    ∃ ys, double P lim q ys = true ∧
      ∀ t, t ∈ xs ∨ (t ∈ ms ∧ t < q) → t ∈ ys := by
  induction ms generalizing xs with
  | nil => contradiction
  | cons r rs ih =>
    rw [largeTail,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at h
    obtain ⟨le,rest⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hq with eq|mem
    · subst q
      refine ⟨xs,(h.resolve_left (by omega)).1,?_⟩
      rintro t (ht|⟨ht,hl⟩)
      · exact ht
      rcases List.mem_cons.mp ht with a|a
      · omega
      have := le t a
      omega
    have lr := le _ mem
    obtain ⟨ys,hy,hys⟩ := ih rest mem (h.resolve_left (by omega)).2
    refine ⟨ys,hy,?_⟩
    rintro t (ht|⟨ht,hl⟩)
    · exact hys t (Or.inl (List.mem_cons_of_mem _ ht))
    rcases List.mem_cons.mp ht with a|a
    · exact hys t (Or.inl (List.mem_cons.mpr (Or.inl a)))
    exact hys t (Or.inr ⟨a,hl⟩)

end Cubic
