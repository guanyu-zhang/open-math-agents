import OMAReductions.R_oeis_a280074_R1
import Mathlib

/-! Arithmetic checks for an independent census of consecutive integers
divisible by cubes (OEIS A280074). -/
namespace CubeCensus

def hasCube (u : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p^3 ∣ u
def small (u : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ 3000 ∧ p^3 ∣ u
def medium (u : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 3000 < p ∧ p ≤ 1200000 ∧ p^3 ∣ u
def large (u : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 1200000 < p ∧ p^3 ∣ u

/-- The sorted list contains large multiples and both ends of every
pair of distinct medium multiples at distance at most seven. -/
def anchor (H u : ℕ) : Prop :=
  1 ≤ u ∧ u ≤ H ∧ (large u ∨ (medium u ∧ ∃ v : ℕ,
    1 ≤ v ∧ v ≤ H ∧ v ≠ u ∧ v ≤ u+7 ∧ u ≤ v+7 ∧ medium v))

theorem missing_is_medium {H u : ℕ} (lo : 1 ≤ u) (hi : u ≤ H) (hu : hasCube u)
    (hs : ¬ small u) (ha : ¬ anchor H u) : medium u := by
  obtain ⟨p,hp,hd⟩ := hu
  have h₁ : 3000 < p := lt_of_not_ge fun h => hs ⟨p,hp,h,hd⟩
  have h₂ : p ≤ 1200000 := le_of_not_gt fun h =>
    ha ⟨lo,hi,Or.inl ⟨p,hp,h,hd⟩⟩
  exact ⟨p,hp,h₁,h₂,hd⟩

theorem atMostOne {H n : ℕ} (hn : 1 ≤ n) (hH : n+7 ≤ H)
    (hc : ∀ i < 8, hasCube (n+i)) {i j : ℕ} (hi : i < 8) (hj : j < 8)
    (si : ¬ small (n+i)) (ai : ¬ anchor H (n+i))
    (sj : ¬ small (n+j)) (aj : ¬ anchor H (n+j)) : i = j := by
  have ui := missing_is_medium (by omega) (by omega) (hc i hi) si ai
  have uj := missing_is_medium (by omega) (by omega) (hc j hj) sj aj
  by_contra h
  exact ai ⟨by omega,by omega,Or.inr ⟨ui,n+j,by omega,by omega,by omega,
    by omega,by omega,uj⟩⟩

/-- If there is no anchor, every position can be assigned a small base,
except at most one position which can be assigned a medium base. -/
theorem lowCase {H n : ℕ} (hn : 1 ≤ n) (hH : n+7 ≤ H)
    (hc : ∀ i < 8, hasCube (n+i)) (none : ∀ i < 8, ¬anchor H (n+i)) :
    ∃ j < 8, ∀ i < 8, small (n+i) ∨ (i = j ∧ medium (n+i)) := by
  by_cases h : ∃ j < 8, ¬ small (n+j)
  · obtain ⟨j,hj,sj⟩ := h
    refine ⟨j,hj,?_⟩
    intro i hi
    by_cases hs : small (n+i)
    · exact Or.inl hs
    · exact Or.inr ⟨atMostOne hn hH hc hi hj hs (none i hi) sj (none j hj),
        missing_is_medium (by omega) (by omega) (hc i hi) hs (none i hi)⟩
  · push Not at h
    exact ⟨0, by decide, fun i hi => Or.inl (h i hi)⟩

/-- Extending a partial residue never skips a possible centre.
Offsets of either sign are represented by the target residue a. -/
theorem extend {M q r k x a : ℕ} (cop : M.Coprime q) (hr : r < M) (hk : k < q)
    (newResidue : r + M*k ≡ a [MOD q]) (old : x ≡ r [MOD M]) (new : x ≡ a [MOD q]) :
    ∃ j : ℕ, x = (r + M*k) + M*q*j := by
  have hsmall : r + M*k < M*q := by
    calc r + M*k < M*(k+1) := by rw [mul_add, mul_one]; omega
         _ ≤ M*q := Nat.mul_le_mul_left _ hk
  have h₁ : x ≡ r+M*k [MOD M] := by
    rw [Nat.add_comm r (M*k)]
    exact old.trans Nat.ModEq.modulus_mul_add.symm
  have h₂ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨h₁,new.trans newResidue.symm⟩
  have h₃ : x%(M*q) = r+M*k :=
    Eq.trans h₂ (Nat.mod_eq_of_lt hsmall)
  exact ⟨x/(M*q),by rw [← h₃, Nat.mod_add_div]⟩

/-- A direct complementary-divisor test, independent of the prime sieve.
r has no divisor in [2,B] after trial division. -/
def passes (B r : ℕ) : Prop :=
  (∀ v : ℕ, 1 < v → r ≠ v^2) ∧
  ∀ d : ℕ, B < d → d^3 ≤ r → ¬ d^2 ∣ r ∧
    (∀ v : ℕ, 1 < v → r ≠ d*v^2)

theorem squareFree {B r : ℕ} (hr : 0 < r)
    (rough : ∀ d : ℕ, 1 < d → d ∣ r → B < d) (test : passes B r)
    (p : ℕ) (hp : 1 < p) : ¬p^2 ∣ r := by
  intro hd
  have hbp : B < p := rough p hp (dvd_trans (by simp) hd)
  by_cases h : p^3 ≤ r
  · exact (test.2 p hbp h).1 hd
  obtain ⟨k,hk⟩ := hd
  have hkp : k < p := by
    by_contra! hpk
    apply h
    rw [hk,pow_succ]
    exact Nat.mul_le_mul_left _ hpk
  have hk2 : 1 < k := by
    by_contra! hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with he | he
    · rw [he,mul_zero] at hk; omega
    · exact test.1 p hp (by rw [hk,he,mul_one])
  have hbk := rough k hk2 (by rw [hk]; exact dvd_mul_left _ _)
  have hkr : k^3 ≤ r := by
    rw [hk,pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hkp.le _)
  exact (test.2 k hbk hkr).2 p hp (by rw [hk,mul_comm])

/-- The integer Newton step never falls below a possible square root. -/
theorem newtonStep {n r v : ℕ} (hr : 0 < r) (hv : v^2 ≤ n) :
    v ≤ (r + n / r) / 2 := by
  have h : 2*v*r ≤ r*r + n := by
    zify at hv ⊢
    nlinarith [sq_nonneg ((r : ℤ) - v)]
  by_contra! hlt
  have h' : r + n / r + 1 ≤ 2*v := by omega
  have hm := Nat.mul_le_mul_right r h'
  have hmod := Nat.mod_lt n hr
  have hdiv := Nat.mod_add_div n r
  nlinarith only [h,hm,hmod,hdiv]

/-- At a non-decreasing step, the current bound is exact for squares. -/
theorem newtonStop {n r v : ℕ} (hv : v^2 = n) (hr : v ≤ r)
    (stop : r ≤ (r + n / r) / 2) : r = v := by
  have h : r ≤ n / r := by omega
  have hm : r*r ≤ n := by apply Nat.mul_le_of_le_div; exact h
  nlinarith

/-- A successful row test. z is the part removed by trial division
through 120. e is the only repeated small prime, or zero if none. -/
def excluded (u : ℕ) : Prop :=
  ∃ z r e : ℕ, u = z*r ∧ 0 < r ∧
    (∀ d : ℕ, 1 < d → d ∣ r → 120 < d) ∧
    (∀ p : ℕ, p.Prime → p ∣ z → p ≤ 120) ∧
    (∀ p : ℕ, p.Prime → p ≤ 120 → p^2 ∣ u → p = e) ∧ passes 120 r

theorem noPair {u : ℕ} (h : excluded u) :
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p^3 ∣ u ∧ q^2 ∣ u := by
  obtain ⟨z,r,e,hu,hr,rough,smooth,unique,test⟩ := h
  have only (p : ℕ) (hp : p.Prime) (hd : p^2 ∣ u) : p = e := by
    apply unique p hp _ hd
    by_contra! hg
    have cop := hp.coprime_iff_not_dvd.mpr (fun ha => not_le.mpr hg (smooth p hp ha))
    exact squareFree hr rough test p hp.one_lt ((cop.pow_left 2).dvd_of_dvd_mul_left (hu ▸ hd))
  rintro ⟨p,q,hp,hq,hne,hd,he⟩
  exact hne ((only p hp (dvd_trans (pow_dvd_pow p (by decide : 2 ≤ 3)) hd)).trans
    (only q hq he).symm)

/-- Interface to H2. The two finite computations establish coverage and
a rejecting offset for each listed start, respectively. -/
theorem toH2 (starts : Set ℕ)
    (cover : ∀ n : ℕ, 1 ≤ n → n ≤ 15629706728408103441368 →
      (∀ i < 8, hasCube (n+i)) → n ∈ starts)
    (check : ∀ n ∈ starts, ∃ i < 8, excluded (n+i)) :
    OMA.R_oeis_a280074_R1.H2 := by
  intro n hn hx h
  have hc (i : ℕ) (hi : i < 8) : hasCube (n+i) := by
    obtain ⟨p,q,hp,_,_,hd,_⟩ := h i hi
    exact ⟨p,hp,hd⟩
  obtain ⟨i,hi,he⟩ := check n (cover n hn hx hc)
  exact noPair he (h i hi)

end CubeCensus
