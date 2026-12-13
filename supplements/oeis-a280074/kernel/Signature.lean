import ForcedOne

namespace CubeGap

open OMA.S_oeis_a280074 (sig)

theorem minThree {d r b : ℕ} (hd : d.Prime) (hr : r.Prime) (hb : b.Prime)
    (h₁ : d ≠ r) (h₂ : d ≠ b) (h₃ : r ≠ b) : 60 ≤ d^2*r*b := by
  have dl := hd.two_le
  have rl := hr.two_le
  have bl := hb.two_le
  have r4 : r ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hr
  have b4 : b ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hb
  rw [mul_assoc]
  rcases lt_or_ge d 3 with h|h
  · have w : 15 ≤ r*b := by
      by_cases a : r < b
      · exact Nat.mul_le_mul (show 3 ≤ r by omega) (show 5 ≤ b by omega)
      exact Nat.mul_le_mul (show 5 ≤ r by omega) (show 3 ≤ b by omega)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left dl 2) w
  rcases lt_or_ge d 4 with h'|h'
  · have w : 10 ≤ r*b := by
      by_cases a : r < b
      · exact Nat.mul_le_mul rl (show 5 ≤ b by omega)
      exact Nat.mul_le_mul (show 5 ≤ r by omega) bl
    exact le_trans (by decide : 60 ≤ 3^2*10) (Nat.mul_le_mul (Nat.pow_le_pow_left h 2) w)
  exact le_trans (by decide : 60 ≤ 4^2*(2*2)) (Nat.mul_le_mul
    (Nat.pow_le_pow_left h' 2) (Nat.mul_le_mul rl bl))

theorem sizes {u p d r e : ℕ} (hu : 0 < u) (ub : u ≤ 15629706728408103441375)
    (pp : p.Prime) (pd : d.Prime) (pr : r.Prime) (he : 3 ≤ e)
    (ep : u.factorization p = e) (ed : u.factorization d = 2)
    (er : u.factorization r = 1) :
    (u.primeFactors.card = 3 ∧ u = p^e*(d^2*r)) ∨
    (4 ≤ u.primeFactors.card ∧ p ≤ 6386553 ∧ (4 ≤ e → p ≤ 127042)) := by
  have a : p ≠ d := by rintro rfl; omega
  have b : p ≠ r := by rintro rfl; omega
  have c : d ≠ r := by rintro rfl; omega
  have inside (v : ℕ) (hv : v.Prime) (ht : 1 ≤ u.factorization v) :
      v ∈ u.primeFactors := by
    have dvd : v^1 ∣ u := (hv.pow_dvd_iff_le_factorization hu.ne').mpr ht
    exact Nat.mem_primeFactors.mpr ⟨hv,by simpa using dvd,hu.ne'⟩
  let S : Finset ℕ := {p,d,r}
  have sub : S ⊆ u.primeFactors := by
    have hp := inside p pp (by omega)
    have hd := inside d pd (by omega)
    have hr := inside r pr (by omega)
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have cc : S.card = 3 := by simp [S,a,b,c]
  rcases eq_or_ne S u.primeFactors with h|h
  · left
    refine ⟨h ▸ cc,?_⟩
    have eq := Nat.prod_primeFactors_pow_factorization hu.ne'
    rw [← h] at eq
    simpa [S,a,b,c,ep,ed,er] using eq
  right
  have strict : S ⊂ u.primeFactors := ⟨sub,fun h' => h (Finset.Subset.antisymm sub h')⟩
  obtain ⟨f,hf,ne⟩ := Finset.exists_of_ssubset strict
  have pf := Nat.prime_of_mem_primeFactors hf
  simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at ne
  have low := minThree pd pr pf c (Ne.symm ne.2.1) (Ne.symm ne.2.2)
  have rel := (((Nat.coprime_primes pf pp).mpr ne.1).pow_right e).mul_right
    ((((Nat.coprime_primes pf pd).mpr ne.2.1).pow_right 2).mul_right
      ((Nat.coprime_primes pf pr).mpr ne.2.2))
  have hdiv := (strengthened hu ub pp pd pr he ep ed er).1
  have w := rel.symm.mul_dvd_of_dvd_of_dvd hdiv (Nat.dvd_of_mem_primeFactors hf)
  have hle := (Nat.le_of_dvd hu w).trans ub
  rw [mul_assoc] at hle
  have card := Finset.card_lt_card strict
  refine ⟨by omega,?_,?_⟩
  · by_contra! hx
    have : 6386554^3 * 60 ≤ 15629706728408103441375 :=
      le_trans (Nat.mul_le_mul ((Nat.pow_le_pow_left hx 3).trans
        (Nat.pow_le_pow_right pp.pos he)) low) hle
    omega
  · intro h4
    by_contra! hx
    have : 127043^4 * 60 ≤ 15629706728408103441375 :=
      le_trans (Nat.mul_le_mul ((Nat.pow_le_pow_left hx 4).trans
        (Nat.pow_le_pow_right pp.pos h4)) low) hle
    omega

theorem sameCard {u v : ℕ} (h : sig u = sig v) : u.primeFactors.card = v.primeFactors.card := by
  simpa [sig] using congrArg Multiset.card h

theorem fourNeedsFour {n z : ℕ} (hn : 1 ≤ n) (hx : n ≤ 15629706728408103441368)
    (lo : n ≤ z) (hi : z ≤ n+7) (hz : 8 ∣ z) (he : z.factorization 2 = 4)
    (hs : ∀ i < 8, sig (n+i) = sig n) : 4 ≤ n.primeFactors.card := by
  obtain ⟨i,ii,h6⟩ : ∃ i < 8, (n+i)%8 = 6 := ⟨(14 - n%8)%8,by omega,by omega⟩
  have ht := (PowerFive.transfer hn lo hi hz hs).2 i ii
  rw [he] at ht
  obtain ⟨p,d,pp,pd,_,ep,ed⟩ := ht
  have er : (n+i).factorization 2 = 1 := by
    have a : 2^1 ∣ n+i := by norm_num; omega
    have b : ¬2^2 ∣ n+i := by norm_num; omega
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+i ≠ 0)] at a b
    omega
  rw [← sameCard (hs i ii)]
  rcases sizes (by omega) (by omega) pp pd Nat.prime_two (by decide : 3 ≤ 4) ep ed er with h|h
  · have eq : n+i = 2*(p^2*d)^2 := h.2.trans (by ring)
    have sq (t : ℕ) : (2*t^2)%8 ≠ 6 := by
      rw [show 2*t^2=2*(t*t) by ring, Nat.mul_mod, Nat.mul_mod t t]
      have v : t%8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases t%8 <;> decide
    rw [eq] at h6
    exact (sq _ h6).elim
  · exact h.1

end CubeGap
