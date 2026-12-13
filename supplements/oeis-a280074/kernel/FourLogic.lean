import FourSearch
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace PowerFour


theorem smallPrime {p : ℕ} (hp : p.Prime) (h : p < 17) :
    p ∈ ([2,3,5,7,11,13] : List ℕ) := by
  exact (show ∀ k < 17, Nat.Prime k → k ∈ ([2,3,5,7,11,13] : List ℕ)
    from by decide +kernel) p h hp

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem inBases {p : ℕ} (hp : p.Prime) (lo : 17 ≤ p) (hi : p ≤ 250018) : p ∈ bases := by
  have hg : good p = true := by
    simp only [good, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, List.contains_iff_mem]
    refine ⟨lo,?_⟩
    by_cases h : p ≤ 500
    · have t : ∀ k < 501, 17 ≤ k → Nat.Prime k → k ∈ ([17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ) := by
        decide +kernel
      exact Or.inl ⟨h,t p (by omega) lo hp⟩
    · right
      change p.gcd (Nat.factorial 500) = 1
      exact hp.coprime_factorial_of_lt (by omega)
  by_cases h : p ≤ 40000
  · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),hg⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr
      ⟨List.mem_range'.mpr ⟨p-40001, by omega, by omega⟩,hg⟩))

def covers (M : ℕ) (ps : List ℕ) : Bool :=
  (([2,3,5,7,11,13] : List ℕ) ++ ps).all
    (fun p => Nat.beq (M%p) 0 && !(Nat.beq (M%(p*p)) 0))

theorem detects {t p M : ℕ} {ps : List ℕ} (hM : covers M ps = true)
    (hp : p.Prime) (hb : 17 ≤ p → p ∈ ps) (hd : p^4 ∣ t) :
    possible M t = true := by
  have hm : p ∈ [2,3,5,7,11,13] ++ ps := by
    rcases lt_or_ge p 17 with h|h
    · exact List.mem_append.mpr (Or.inl (smallPrime hp h))
    · exact List.mem_append.mpr (Or.inr (hb h))
  have h := List.all_eq_true.mp hM p hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ← Bool.not_eq_true,
    ← Nat.dvd_iff_mod_eq_zero] at h
  let c := Nat.gcd t M
  have hc : p ∣ c := Nat.dvd_gcd (dvd_trans (dvd_pow_self _ (by decide : 4 ≠ 0)) hd) h.1
  have ha : p^4 ∣ t.gcd (c^4) := Nat.dvd_gcd hd (pow_dvd_pow_of_dvd hc 4)
  change (!(Nat.beq ((c^3) % (Nat.gcd t (c^4))) 0)) = true
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero]
  intro hh
  have hf := ha.trans hh
  obtain ⟨a,he⟩ := hc
  rw [he,mul_pow,show p^4=p^3*p by ring] at hf
  have ho := hp.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 3) hf)
  have he' : p*p ∣ c := he.symm ▸ mul_dvd_mul_left p ho
  exact h.2 (he'.trans (Nat.gcd_dvd_right _ _))

theorem centre {n y z : ℕ} (hy : n ≤ y) (hu : y ≤ n+7)
    (hz : n ≤ z) (hv : z ≤ n+7) (h : 16 ∣ z) :
    ((y+7)/16)*16 = z ∧ (y+7)%16 ≤ 14 := by omega

theorem foundQuick {M n y z : ℕ} (hy : n ≤ y) (hu : y ≤ n+7)
    (hz : n ≤ z) (hv : z ≤ n+7) (h : 16 ∣ z)
    (hc : ∀ t : ℕ, n ≤ t → t ≤ n+7 → possible M t = true) :
    quick M y = true := by
  obtain ⟨he,hr⟩ := centre hy hu hz hv h
  simp only [quick, he, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  refine ⟨⟨hr, ?_⟩, ?_⟩
  · by_cases x : z ≤ n+3
    · left; apply hc <;> omega
    · right; apply hc <;> omega
  · by_cases x : z ≤ n+4
    · left; refine ⟨⟨?_,?_⟩,?_⟩ <;> apply hc <;> omega
    · right; refine ⟨⟨?_,?_⟩,?_⟩ <;> apply hc <;> omega

theorem found {M n y z : ℕ} (hy : n ≤ y) (hu : y ≤ n+7)
    (hz : n ≤ z) (hv : z ≤ n+7) (h : 16 ∣ z)
    (hc : ∀ t : ℕ, n ≤ t → t ≤ n+7 → possible M t = true) :
    nearby M y = true := by
  unfold nearby
  rw [Bool.and_eq_true, List.any_eq_true]
  refine ⟨foundQuick hy hu hz hv h hc,n+7-y,List.mem_range.mpr (by omega),?_⟩
  rw [List.all_eq_true]
  intro i hi
  have := List.mem_range.mp hi
  apply hc <;> omega

/-- If a is a checked inverse of s modulo m, the residue of k is forced. -/
theorem recover {s a m k d : ℕ} (hm : 1 < m) (ha : (s*a)%m = 1)
    (h : s*k ≡ d [MOD m]) : k%m = (d*a)%m := by
  have hinv : s*a ≡ 1 [MOD m] := Eq.trans ha (Nat.mod_eq_of_lt hm).symm
  have h' := h.mul_right a
  rw [show s*k*a = s*a*k by ring] at h'
  have ht := hinv.mul_right k
  rw [one_mul] at ht
  exact ht.symm.trans h'

theorem sweep_sound {M y s k : ℕ} (hs : 0 < s)
    (h : sweep M y s = true) (hu : y+s*k ≤ top) (hN : nearby M (y+s*k) = true) : False := by
  have hk : k ≤ (top-y)/s := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm k s]
    omega
  have hy : Nat.ble y top = true := Nat.ble_eq.mpr (by omega)
  unfold sweep at h
  rw [if_pos hy] at h
  have ht := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  rw [hN] at ht
  contradiction

end PowerFour
