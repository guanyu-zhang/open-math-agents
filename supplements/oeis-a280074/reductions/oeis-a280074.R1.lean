import OMAStatements.S_oeis_a280074
import Mathlib

/-!
OEIS A280074. Separate the two minima at length eight.
https://oeis.org/A280074 and https://oeis.org/A034173
The two witnesses are respectively from @wzwzwz9394 on Left to Solve
(2026-12-12) and David Wasserman on OEIS (2019-01-05).
-/

namespace OMA.R_oeis_a280074_R1
open OMA.S_oeis_a280074 (sd sig leastRunSd A034173)

/-- Two explicit runs give nonempty sets for both minima. -/
def H1 : Prop :=
  (∀ i : ℕ, i < 8 → sd (15629706728408103441368 + i) = 270) ∧
  (∀ i : ℕ, i < 8 → sig (108111092880293127811946663766147737122 + i) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ))

/-- The finite exclusion proved by the accompanying integer enumeration. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 15629706728408103441368 →
    ¬ (∀ i : ℕ, i < 8 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
       p^3 ∣ n+i ∧ q^2 ∣ n+i)

theorem mem_sig_of_dvd {n : ℕ} (hn : n ≠ 0) (hd : 2 ∣ n) :
    n.factorization 2 ∈ sig n :=
  Multiset.mem_map.mpr ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn⟩,rfl⟩

/-- A multiple of 8 and a number congruent to 4 modulo 8 supply two
different entries of the same multiset, each at every position. -/
theorem required {n : ℕ} (hn : 1 ≤ n)
    (hs : ∀ i : ℕ, i < 8 → sig (n+i) = sig n) :
    ∀ i : ℕ, i < 8 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p^3 ∣ n+i ∧ q^2 ∣ n+i := by
  obtain ⟨a,ha,h8⟩ : ∃ a : ℕ, a < 8 ∧ 2^3 ∣ n+a :=
    ⟨(8 - n%8)%8, by omega, by norm_num; omega⟩
  obtain ⟨b,hb,h4,hnot⟩ : ∃ b : ℕ, b < 8 ∧ 2^2 ∣ n+b ∧ ¬2^3 ∣ n+b :=
    ⟨(12 - n%8)%8, by omega, by norm_num; omega, by norm_num; omega⟩
  have ge : 3 ≤ (n+a).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h8
  have eq : (n+b).factorization 2 = 2 := by
    have ht := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+b ≠ 0)).mp h4
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+b ≠ 0)] at hnot
    omega
  intro i hi
  have he : (n+a).factorization 2 ∈ sig (n+i) := by
    rw [hs i hi, ← hs a ha]
    exact mem_sig_of_dvd (by omega) (dvd_trans (by decide : 2 ∣ 2^3) h8)
  have ht : 2 ∈ sig (n+i) := by
    rw [hs i hi, ← hs b hb, ← eq]
    exact mem_sig_of_dvd (by omega) (dvd_trans (by decide : 2 ∣ 2^2) h4)
  obtain ⟨p,hp,ep⟩ := Multiset.mem_map.mp he
  obtain ⟨q,hq,eq'⟩ := Multiset.mem_map.mp ht
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  have hnil : n+i ≠ 0 := by omega
  refine ⟨p,q,pp,pq,?_,(pp.pow_dvd_iff_le_factorization hnil).mpr ?_,
    (pq.pow_dvd_iff_le_factorization hnil).mpr ?_⟩
  · intro e
    subst q
    exact (by decide : ¬ (3:ℕ) ≤ 2) (by rw [← eq', ep]; exact ge)
  · rw [ep]; exact ge
  · exact eq'.ge

theorem bounds (h : H1) :
    (1 ≤ leastRunSd 8 ∧ leastRunSd 8 ≤ 15629706728408103441368) ∧
    (1 ≤ A034173 8 ∧ A034173 8 ≤ 108111092880293127811946663766147737122 ∧ ∀ i : ℕ, i < 8 → sig (A034173 8+i) = sig (A034173 8)) := by
  have hx : 15629706728408103441368 ∈ {n : ℕ | 1 ≤ n ∧ ∀ i < 8, sd (n+i) = sd n} :=
    ⟨by decide, fun i hi => (h.1 i hi).trans (h.1 0 (by decide)).symm⟩
  have hy : 108111092880293127811946663766147737122 ∈ {n : ℕ | 1 ≤ n ∧ ∀ i < 8, sig (n+i) = sig n} :=
    ⟨by decide, fun i hi => (h.2 i hi).trans (h.2 0 (by decide)).symm⟩
  exact ⟨⟨(Nat.sInf_mem ⟨_,hx⟩).1, Nat.sInf_le hx⟩,
    (Nat.sInf_mem ⟨_,hy⟩).1, Nat.sInf_le hy, (Nat.sInf_mem ⟨_,hy⟩).2⟩

theorem separation (h : H1) (e : H2) :
    leastRunSd 8 ≤ 15629706728408103441368 ∧ 15629706728408103441368 < A034173 8 ∧ A034173 8 ≤ 108111092880293127811946663766147737122 := by
  obtain ⟨⟨_,ha⟩,hb,hc,hd⟩ := bounds h
  exact ⟨ha,lt_of_not_ge (fun hx => e _ hb hx (required hb hd)),hc⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280074.main := by
  intro h e
  obtain ⟨a,b,_⟩ := separation h e
  exact ⟨8,by decide,ne_of_lt (lt_of_le_of_lt a b)⟩

end OMA.R_oeis_a280074_R1
