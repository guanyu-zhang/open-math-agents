import Mathlib

/-! Arithmetic lemmas used to check the sieve for OEIS A280074. -/

namespace EightSieve

/-- If a square remains after trial division below d, the residue must
equal that square. The implementation also handles 1 separately. -/
theorem remainingSquare {r d p : ℕ} (hr : 0 < r) (small : r < d^3)
    (rough : ∀ t : ℕ, t.Prime → t ∣ r → d ≤ t)
    (hp : p.Prime) (hs : p^2 ∣ r) : r = p^2 := by
  have hd := rough p hp (dvd_trans (by simp) hs)
  obtain ⟨k,hk⟩ := hs
  by_cases h : k = 1
  · simpa [h] using hk
  obtain ⟨t,ht,hdiv⟩ := Nat.exists_prime_and_dvd h
  have hdt := rough t ht (dvd_trans hdiv (by rw [hk]; exact dvd_mul_left _ _))
  have htk := Nat.le_of_dvd (by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hk; omega : 0 < k) hdiv
  apply False.elim (not_le_of_gt small ?_)
  calc d^3 = d^2 * d := by ring
       _ ≤ p^2 * k := Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (hdt.trans htk)
       _ = r := hk.symm

/-- If the two ratios are strictly ordered, they cannot both be on
the high side of a near equality. -/
theorem gap {m n p q r s : ℕ} (hm : 1 ≤ m) (hs : 0 < s)
    (wide : 7*s < p^2) (order : q*r < p*s)
    (high : n*s^3 ≤ m*r^3) : n*q^3 + 7 < m*p^3 := by
  have hstep : (q*r)^3 + (p*s)^2 ≤ (p*s)^3 := by
    have t : (q*r)^3 ≤ (q*r)*(p*s)^2 := by
      rw [show (q*r)^3 = (q*r)*(q*r)^2 by ring]
      gcongr
    calc
      _ ≤ (q*r+1)*(p*s)^2 := by nlinarith only [t]
      _ ≤ (p*s)*(p*s)^2 := Nat.mul_le_mul_right _ order
      _ = _ := by ring
  have hx : (n*q^3+7)*s^3 < m*p^3*s^3 := by
    calc
      _ = (n*s^3)*q^3 + (7*s)*s^2 := by ring
      _ < (m*r^3)*q^3 + p^2*s^2 :=
        Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ high)
          (Nat.mul_lt_mul_of_pos_right wide (by positivity))
      _ = m*(q*r)^3 + (p*s)^2 := by ring
      _ ≤ m*((q*r)^3 + (p*s)^2) := by
        rw [mul_add]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right ((p*s)^2) hm) _
      _ ≤ m*(p*s)^3 := Nat.mul_le_mul_left _ hstep
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right hx

/-- At an interior mediant, an undiscovered pair must lie on the side
selected by the comparison of the two cubes. -/
theorem direction {m n p q r s : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hp : 900000 < p) (hq : 900000 < q)
    (hr : 1 ≤ r ∧ r ≤ 16000000) (hs : 1 ≤ s ∧ s ≤ 16000000)
    (h₁ : m*p^3 ≤ n*q^3+7) (h₂ : n*q^3 ≤ m*p^3+7) :
    (q*r < p*s → m*r^3 < n*s^3) ∧ (p*s < q*r → n*s^3 < m*r^3) := by
  have a : 7*s < p^2 := by
    have : 810001800001 ≤ p^2 := Nat.pow_le_pow_left hp 2
    omega
  have b : 7*r < q^2 := by
    have : 810001800001 ≤ q^2 := Nat.pow_le_pow_left hq 2
    omega
  exact ⟨fun h => lt_of_not_ge (fun t => not_lt_of_ge h₁ (gap hm hs.1 a h t)),
    fun h => lt_of_not_ge (fun t => not_lt_of_ge h₂ (gap hn hr.1 b h t))⟩

/-- Both coordinates of an interior fraction dominate the mediant's.
The endpoints a/b, c/d are Farey neighbours. -/
theorem stop {a b c d p q : ℕ} (det : b*c = a*d+1)
    (l : q*a < p*b) (u : p*d < q*c) : a+c ≤ p ∧ b+d ≤ q := by
  constructor
  · have h₁ := Nat.mul_le_mul_left c (show q*a+1 ≤ p*b by omega)
    have h₂ := Nat.mul_le_mul_left a (show p*d+1 ≤ q*c by omega)
    have h₃ := congrArg (p * ·) det
    nlinarith only [h₁,h₂,h₃]
  · have h₁ := Nat.mul_le_mul_left d (show q*a+1 ≤ p*b by omega)
    have h₂ := Nat.mul_le_mul_left b (show p*d+1 ≤ q*c by omega)
    have h₃ := congrArg (q * ·) det
    nlinarith only [h₁,h₂,h₃]

/-- The case split for the seven odd prime cubes. -/
theorem cases_cover {g l m s : ℕ} (h : g+l+m+s=7) :
    2 ≤ g ∨ (2 ≤ l ∧ 6 ≤ l+m+s) ∨ (1 ≤ g ∧ 5 ≤ m+s) ∨
    (3 ≤ m ∧ 6 ≤ m+s) ∨ 7 ≤ s ∨ (1 ≤ m ∧ 6 ≤ s) ∨
    (1 ≤ l ∧ 5 ≤ s) ∨ (2 ≤ m ∧ 4 ≤ s) := by omega


/-- On any interval of length eight, each odd prime can mark at most
one position by divisibility by its cube. -/
theorem distinct {n p i j : ℕ} (hp : 3 ≤ p) (hi : i < 8) (hj : j < 8)
    (h₁ : p^3 ∣ n+i) (h₂ : p^3 ∣ n+j) : i=j := by
  have hl : 27 ≤ p^3 := Nat.pow_le_pow_left hp 3
  by_cases h : i < j
  · have := Nat.le_of_dvd (by omega : 0 < n+j-(n+i)) (Nat.dvd_sub h₂ h₁)
    omega
  by_contra he
  have := Nat.le_of_dvd (by omega : 0 < n+i-(n+j)) (Nat.dvd_sub h₁ h₂)
  omega

theorem cofactor_bound {n p q : ℕ} (hn : 0 < n) (h : n ≤ 15629706728408103441375)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (cubeP : p^3 ∣ n) (sqQ : q^2 ∣ n) :
    p < 16000000 ∧ ∃ m : ℕ, n=p^3*m ∧ q^2 ∣ m ∧ 4 ≤ m := by
  obtain ⟨m,hm⟩ := cubeP
  have hc := (Nat.coprime_primes hq hp).mpr (Ne.symm hne)
  have hd : q^2 ∣ m := ((hc.pow_left 2).pow_right 3).dvd_of_dvd_mul_left (hm ▸ sqQ)
  have hl : 4 ≤ m := le_trans (Nat.pow_le_pow_left hq.two_le 2)
    (Nat.le_of_dvd (by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at hm; omega) hd)
  refine ⟨?_,m,hm,hd,hl⟩
  by_contra! he
  have : 16384000000000000000000 ≤ p^3*m := Nat.mul_le_mul (Nat.pow_le_pow_left he 3) hl
  omega

end EightSieve
