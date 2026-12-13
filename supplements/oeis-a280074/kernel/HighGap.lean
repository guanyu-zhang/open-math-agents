import HighCover

namespace BigPair
open BatchCube Cubic

theorem clear {k h z l w n : ℕ} (pos : 1 ≤ h) (bound : h+n ≤ 1200001)
    (pre : Prefix k h n z) (cert : Sheet k h z l w []) :
    ∀ p ∈ medium, h ≤ p → p < h+n → ∀ q ∈ medium, l ≤ q → q < l+w →
      ∃ a, p^3*a%q^3 = 1 ∧ interior (q^3) a (top/p^3) := by
  obtain ⟨len,he⟩ := pre
  let ps := columns h n
  have eql : z = vec k (fetch ps) := by
    rw [← len,← he,encode_linear]
  have range (j : ℕ) (hj : j < k) : h ≤ fetch ps j ∧ fetch ps j < h+n := by
    have hm : fetch ps j ∈ ps := fetch_mem (by change j < (columns h n).length; omega)
    obtain ⟨i,hi,ei⟩ := List.mem_range'.mp (List.mem_filter.mp hm).1
    omega
  have hlo (j : ℕ) (hj : j < k) : fetch ps j < 2^21 := by have := range j hj; omega
  intro p hp pl pu q hq ql qu
  obtain ⟨i,hi,eq⟩ := fetch_index (cutout hp pl pu)
  have index : i < k := by omega
  obtain ⟨rows,ok,keys,rest⟩ := cert
  have qm := cutout hq ql qu
  rw [← keys] at qm
  obtain ⟨⟨q',js⟩,hm,eq'⟩ := List.mem_map.mp qm
  change q'=q at eq'
  subst q'
  have skip : i ∉ js := by
    intro hj
    have bad : (q,js) ∈ exceptional rows := by
      apply List.mem_filter.mpr
      exact ⟨hm,by cases js <;> simp_all only [List.not_mem_nil,List.isEmpty_cons,Bool.not_false]⟩
    rw [rest] at bad
    exact List.not_mem_nil bad
  have hiq : q^3 < cut := by
    obtain ⟨j,hj,ej⟩ := List.mem_range'.mp (List.mem_filter.mp hq).1
    exact (Nat.pow_le_pow_left (by omega : q ≤ 1200000) 3).trans_lt (by decide)
  have loq : 1 < q^3 := by
    obtain ⟨j,hj,ej⟩ := List.mem_range'.mp (List.mem_filter.mp hq).1
    exact lt_of_lt_of_le (by decide : 1 < 3^3) (Nat.pow_le_pow_left (by omega : 3 ≤ q) 3)
  have hy : top/p^3 ≤ top/h^3 :=
    Nat.div_le_div_left (Nat.pow_le_pow_left pl 3) (pow_pos pos _)
  have key := ok _ hm
  rw [eql] at key
  have truth := valid_at key hlo loq hiq index skip (lim:=top/p^3)
  change fetch ps i = p at eq
  rw [eq] at truth
  exact truth hy

theorem gap {p q x y : ℕ} (lp : 1 ≤ p) (lq : 3 ≤ q)
    (test : ∃ a, p^3*a%q^3=1 ∧ interior (q^3) a (top/p^3))
    (px : p^3 ∣ x) (qy : q^3 ∣ y) (bound : x ≤ top)
    (ne : x ≠ y) (h1 : x ≤ y+7) (h2 : y ≤ x+7) : False := by
  obtain ⟨k, rfl⟩ := px
  obtain ⟨a,inv,inter⟩ := test
  have pos : 1 < q^3 := lt_of_lt_of_le (by decide : 1 < 3^3) (Nat.pow_le_pow_left lq _)
  have cap : k ≤ top/p^3 := by rw [Nat.le_div_iff_mul_le (pow_pos lp _),mul_comm]; exact bound
  have d (j : ℕ) (l : 1 ≤ j) (u : j ≤ 7) : j ∣ 420 := by
    have hj : j ∈ ([1,2,3,4,5,6,7] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    exact (show ∀ i ∈ ([1,2,3,4,5,6,7] : List ℕ), i ∣ 420 from by decide +kernel) _ hj
  rcases lt_or_gt_of_ne ne with l|l
  · have hm : q^3 ∣ p^3*k+(y-p^3*k) := by rwa [Nat.add_sub_of_le l.le]
    exact (backward pos inv hm (d _ (by omega) (by omega)) cap).1 inter
  have hm : p^3*k ≡ p^3*k-y [MOD q^3] := by
    symm
    rw [Nat.modEq_iff_dvd' (by omega)]
    rwa [show p^3*k-(p^3*k-y)=y by omega]
  exact (forward pos inv hm (d _ (by omega) (by omega)) cap).1 inter

end BigPair
