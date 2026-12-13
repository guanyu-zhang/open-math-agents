import FiveSearch
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace PowerFive


theorem smallPrime {p : ℕ} (hp : p.Prime) (h : p < 17) :
    p ∈ ([2,3,5,7,11,13] : List ℕ) := by
  exact (show ∀ k < 17, Nat.Prime k → k ∈ ([2,3,5,7,11,13] : List ℕ)
    from by decide +kernel) p h hp

def good (p : Nat) : Bool :=
  (Nat.ble 17 p && Nat.ble p 20815) &&
  (Nat.ble p 144 && [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139].contains p ||
    Nat.beq (Nat.gcd p 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000) 1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem exactList : bases = (List.range 20816).filter good := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem inBases {p : ℕ} (hp : p.Prime) (lo : 17 ≤ p) (hi : p ≤ 20815) : p ∈ bases := by
  rw [exactList]
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
  unfold good
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq]
  refine ⟨⟨lo,hi⟩, ?_⟩
  by_cases h : p ≤ 144
  · have t : ∀ k < 145, 17 ≤ k → Nat.Prime k → [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139].contains k = true :=
      by decide +kernel
    exact Or.inl ⟨h,t p (by omega) lo hp⟩
  · right
    change p.gcd (Nat.factorial 144) = 1
    exact hp.coprime_factorial_of_lt (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem multTest : (([2,3,5,7,11,13] : List ℕ) ++ bases).all
    (fun p => Nat.beq (mult%p) 0 && !(Nat.beq (mult%(p*p)) 0)) = true := by
  decide +kernel

theorem detects {t p : ℕ} (hp : p.Prime) (hb : p ≤ 20815) (hd : p^5 ∣ t) :
    possible t = true := by
  have hm : p ∈ [2,3,5,7,11,13] ++ bases := by
    rcases lt_or_ge p 17 with h|h
    · exact List.mem_append.mpr (Or.inl (smallPrime hp h))
    · exact List.mem_append.mpr (Or.inr (inBases hp h hb))
  have h := List.all_eq_true.mp multTest p hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ← Bool.not_eq_true,
    ← Nat.dvd_iff_mod_eq_zero] at h
  have ha : p^5 ∣ t.gcd (mult^5) := Nat.dvd_gcd hd (pow_dvd_pow_of_dvd h.1 5)
  unfold possible
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero]
  intro hh
  have hf := ha.trans hh
  obtain ⟨a,he⟩ := h.1
  rw [he,mul_pow,show p^5=p^4*p by ring] at hf
  have ho := hp.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 4) hf)
  exact h.2 (he.symm ▸ mul_dvd_mul_left p ho)

theorem centre {n y z : ℕ} (hy : n ≤ y) (hu : y ≤ n+7)
    (hz : n ≤ z) (hv : z ≤ n+7) (h : 32 ∣ z) :
    ((y+7)/32)*32 = z ∧ (y+7)%32 ≤ 14 := by omega

theorem foundQuick {n y z : ℕ} (hy : n ≤ y) (hu : y ≤ n+7)
    (hz : n ≤ z) (hv : z ≤ n+7) (h : 32 ∣ z)
    (hc : ∀ t : ℕ, n ≤ t → t ≤ n+7 → possible t = true) :
    quick y = true := by
  obtain ⟨he,hr⟩ := centre hy hu hz hv h
  simp only [quick, he, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  refine ⟨⟨hr, ?_⟩, ?_⟩
  · by_cases x : z ≤ n+3
    · left; apply hc <;> omega
    · right; apply hc <;> omega
  · by_cases x : z ≤ n+4
    · left; refine ⟨⟨?_,?_⟩,?_⟩ <;> apply hc <;> omega
    · right; refine ⟨⟨?_,?_⟩,?_⟩ <;> apply hc <;> omega

theorem found {n y z : ℕ} (hy : n ≤ y) (hu : y ≤ n+7)
    (hz : n ≤ z) (hv : z ≤ n+7) (h : 32 ∣ z)
    (hc : ∀ t : ℕ, n ≤ t → t ≤ n+7 → possible t = true) :
    nearby y = true := by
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

theorem residue32 {y s k a : ℕ} (ha : (s*a)%32 = 1) :
    k%32 = (((y+s*k+7)%32 + 32 - (y+7)%32)*a)%32 := by
  apply recover (by decide) ha
  have hm := (Nat.mod_modEq (y+7) 32)
  apply hm.symm.add_left_cancel
  change (y+7+s*k)%32 = ((y+7)%32+((y+s*k+7)%32+32-(y+7)%32))%32
  rw [Nat.add_sub_of_le (by omega : (y+7)%32 ≤ (y+s*k+7)%32+32)]
  rw [Nat.add_mod_right, Nat.mod_mod]
  congr 1
  omega

theorem jump_sound {y s k : ℕ} (hs : 0 < s)
    (h : jump y s = true) (hu : y+s*k ≤ top) (hN : nearby (y+s*k) = true) : False := by
  have hk : k ≤ (top-y)/s := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm k s]
    omega
  let d := (y+s*k+7)%32
  have hd : d < 15 := by
    simp only [nearby, quick, Bool.and_eq_true, Nat.ble_eq] at hN
    exact Nat.lt_succ_of_le hN.1.1.1
  unfold jump at h
  dsimp only at h
  rw [Bool.and_eq_true,Nat.beq_eq,List.all_eq_true] at h
  have hw := residue32 (y:=y) (k:=k) h.1
  have ht := h.2 d (List.mem_range.mpr hd)
  dsimp only [d] at ht
  have hv := List.all_eq_true.mp ht (k/32)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk)))
  rw [← hw, Nat.mod_add_div, hN, show Nat.ble (y+s*k) top = true from Nat.ble_eq.mpr hu] at hv
  contradiction

theorem sweep_sound {y s k : ℕ} (hs : 0 < s)
    (h : sweep y s = true) (hu : y+s*k ≤ top) (hN : nearby (y+s*k) = true) : False := by
  have hk : k ≤ (top-y)/s := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm k s]
    omega
  have hy : Nat.ble y top = true := Nat.ble_eq.mpr (by omega)
  unfold sweep at h
  rw [if_pos hy] at h
  split at h
  · exact jump_sound hs h hu hN
  · have ht := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    rw [hN] at ht
    contradiction

end PowerFive
