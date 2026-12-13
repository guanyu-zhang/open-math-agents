import FiveBoundary

namespace CubeGap
open OMA.S_oeis_a280074 (sig)
open OMA.R_oeis_a280074_R1 (mem_sig_of_dvd)

/-- A position congruent to two modulo four forces a first power at every position. -/
theorem firstPower {n : ℕ} (hs : ∀ i < 8, sig (n+i) = sig n)
    (i : ℕ) (hi : i < 8) : ∃ r : ℕ, r.Prime ∧ (n+i).factorization r = 1 := by
  obtain ⟨a,ha,h₂,h₄⟩ : ∃ a : ℕ, a < 8 ∧ 2 ∣ n+a ∧ ¬2^2 ∣ n+a :=
    ⟨(6 - n%4)%4, by omega, by omega, by norm_num; omega⟩
  have eq : (n+a).factorization 2 = 1 := by
    have hd : 2^1 ∣ n+a := by simpa using h₂
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+a ≠ 0)] at hd h₄
    omega
  have hm : 1 ∈ sig (n+i) := by
    rw [hs i hi, ← hs a ha, ← eq]
    exact mem_sig_of_dvd (by omega) h₂
  obtain ⟨r,hr,he⟩ := Multiset.mem_map.mp hm
  exact ⟨r,Nat.prime_of_mem_primeFactors hr,he⟩

theorem strengthened {u p d r e : ℕ} (hu : 0 < u) (ub : u ≤ 15629706728408103441375)
    (pp : p.Prime) (pd : d.Prime) (pr : r.Prime) (he : 3 ≤ e)
    (ep : u.factorization p = e) (ed : u.factorization d = 2)
    (er : u.factorization r = 1) :
    p^e*(d^2*r) ∣ u ∧ 12 ≤ d^2*r ∧ p ≤ 10920852 ∧ (4 ≤ e → p ≤ 189973) := by
  have hp : p^e ∣ u := (pp.pow_dvd_iff_le_factorization hu.ne').mpr ep.ge
  have hd : d^2 ∣ u := (pd.pow_dvd_iff_le_factorization hu.ne').mpr ed.ge
  have hr : r ∣ u := by
    have ht : r^1 ∣ u := (pr.pow_dvd_iff_le_factorization hu.ne').mpr er.ge
    simpa using ht
  have anti : p ≠ d := by rintro rfl; omega
  have diff : p ≠ r := by rintro rfl; omega
  have neq : d ≠ r := by rintro rfl; omega
  have h₁ := ((Nat.coprime_primes pd pr).mpr neq).pow_left 2
  have h₂ := (((Nat.coprime_primes pp pd).mpr anti).pow_right 2).mul_right
    ((Nat.coprime_primes pp pr).mpr diff)
  have div := (h₂.pow_left e).mul_dvd_of_dvd_of_dvd hp (h₁.mul_dvd_of_dvd_of_dvd hd hr)
  have lo : 12 ≤ d^2*r := by
    have hl := pd.two_le
    have hr' := pr.two_le
    by_cases h : d = 2
    · rw [h]
      exact Nat.mul_le_mul_left (2^2) (show 3 ≤ r by omega)
    · exact le_trans (by decide : 12 ≤ 3^2*2)
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hr')
  refine ⟨div,lo,?_,?_⟩
  · by_contra! h
    have bad : 10920853^3 * 12 ≤ u := le_trans
      (Nat.mul_le_mul ((Nat.pow_le_pow_left h 3).trans
        (Nat.pow_le_pow_right pp.pos he)) lo) (Nat.le_of_dvd hu div)
    omega
  · intro h₄
    by_contra! h
    have bad : 189974^4 * 12 ≤ u := le_trans
      (Nat.mul_le_mul ((Nat.pow_le_pow_left h 4).trans
        (Nat.pow_le_pow_right pp.pos h₄)) lo) (Nat.le_of_dvd hu div)
    omega

end CubeGap
