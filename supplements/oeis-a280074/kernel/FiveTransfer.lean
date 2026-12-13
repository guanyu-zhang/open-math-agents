import FiveExclude
import FiveBatch

namespace PowerFive

open OMA.S_oeis_a280074 (sig leastRunSd A034173)
open OMA.R_oeis_a280074_R1 (mem_sig_of_dvd bounds)

/-- Each position must realize the valuation at 2 of the unique multiple
of eight, as well as the exact exponent two from the residue four. -/
def forced (e u : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
    u.factorization p = e ∧ u.factorization q = 2

theorem transfer {n z : ℕ} (hn : 1 ≤ n) (lo : n ≤ z) (up : z ≤ n+7)
    (hz : 8 ∣ z) (hs : ∀ i < 8, sig (n+i) = sig n) :
    3 ≤ z.factorization 2 ∧ ∀ i < 8, forced (z.factorization 2) (n+i) := by
  have he : 3 ≤ z.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hz
  obtain ⟨b,hb,h4,hnot⟩ : ∃ b : ℕ, b < 8 ∧ 2^2 ∣ n+b ∧ ¬2^3 ∣ n+b :=
    ⟨(12 - n%8)%8, by omega, by norm_num; omega, by norm_num; omega⟩
  have eq : (n+b).factorization 2 = 2 := by
    have ht := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+b ≠ 0)).mp h4
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+b ≠ 0)] at hnot
    omega
  have hz' : sig z = sig n := by
    simpa only [Nat.add_sub_of_le lo] using hs (z-n) (by omega)
  refine ⟨he,?_⟩
  intro i hi
  have hm : z.factorization 2 ∈ sig (n+i) := by
    rw [hs i hi, ← hz']
    exact mem_sig_of_dvd (by omega) (dvd_trans (by decide : 2 ∣ 8) hz)
  have ht : 2 ∈ sig (n+i) := by
    rw [hs i hi, ← hs b hb, ← eq]
    exact mem_sig_of_dvd (by omega) (dvd_trans (by decide : 2 ∣ 2^2) h4)
  obtain ⟨p,hp,ep⟩ := Multiset.mem_map.mp hm
  obtain ⟨q,hq,eq'⟩ := Multiset.mem_map.mp ht
  refine ⟨p,q,Nat.prime_of_mem_primeFactors hp,Nat.prime_of_mem_primeFactors hq,?_,ep,eq'⟩
  intro h
  subst q
  exact (by decide : ¬ (3:ℕ) ≤ 2) (by rw [← eq', ep]; exact he)

theorem excludeHigh {n z : ℕ} (hn : 1 ≤ n) (hx : n ≤ 15629706728408103441368)
    (lo : n ≤ z) (up : z ≤ n+7) (hz : 32 ∣ z)
    (hs : ∀ i < 8, sig (n+i) = sig n) : False := by
  have he : 5 ≤ z.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hz
  have ht := transfer hn lo up (dvd_trans (by decide : 8 ∣ 32) hz) hs
  apply noWindow checklow checkhigh hn hx ⟨z,lo,up,hz⟩
  intro i hi
  obtain ⟨p,q,pp,pq,ne,ep,eq⟩ := ht.2 i hi
  have hd : p^5 ∣ n+i :=
    (pp.pow_dvd_iff_le_factorization (by omega)).mpr (ep.symm ▸ he)
  have hf : q^2 ∣ n+i :=
    (pq.pow_dvd_iff_le_factorization (by omega)).mpr eq.ge
  exact ⟨p,pp,baseBound (by omega) (by unfold top; omega) pp pq ne hd hf,hd⟩

/-- Unconditional restriction on every potential earlier start. -/
theorem restrict {n : ℕ} (hn : 1 ≤ n) (hx : n ≤ 15629706728408103441368)
    (hs : ∀ i < 8, sig (n+i) = sig n) :
    ∃ z e : ℕ, n ≤ z ∧ z ≤ n+7 ∧ 8 ∣ z ∧ e = z.factorization 2 ∧
    3 ≤ e ∧ e ≤ 4 ∧ ∀ i < 8, forced e (n+i) := by
  let z := n + (8 - n%8)%8
  have hl : n ≤ z := by unfold z; omega
  have hu : z ≤ n+7 := by unfold z; omega
  have hz : 8 ∣ z := by unfold z; omega
  obtain ⟨he,ha⟩ := transfer hn hl hu hz hs
  refine ⟨z,z.factorization 2,hl,hu,hz,rfl,he,?_,ha⟩
  by_contra! hb
  have hd : 2^5 ∣ z := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hb
  exact excludeHigh hn hx hl hu hd hs

/-- A statement on the actual minima, without any assumption about a search. -/
theorem alternative :
    (1 ≤ leastRunSd 8 ∧ leastRunSd 8 ≤ 15629706728408103441368) ∧
    (15629706728408103441368 < A034173 8 ∨
      ∃ z e : ℕ, A034173 8 ≤ z ∧ z ≤ A034173 8+7 ∧ 8 ∣ z ∧
      e = z.factorization 2 ∧ 3 ≤ e ∧ e ≤ 4 ∧
      ∀ i < 8, forced e (A034173 8+i)) := by
  obtain ⟨hb,hn,_,hs⟩ := bounds RunCertificates.runs
  refine ⟨hb,?_⟩
  rcases lt_or_ge 15629706728408103441368 (A034173 8) with h|h
  · exact Or.inl h
  · exact Or.inr (restrict hn h hs)

end PowerFive
