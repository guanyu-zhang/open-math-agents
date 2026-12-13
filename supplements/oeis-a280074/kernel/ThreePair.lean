import ThreeMasks

namespace Cubic

theorem across_sound {P Q d lim k : ℕ} {ps : List ℕ}
    (hk : k ≤ lim) (hq : 0 < Q)
    (h : across P Q d ps lim (k%Q) = true) :
    localCheck true ps (P*k+7) (128 ||| (1 <<< d)) = true := by
  have hle := (Nat.mod_le k Q).trans hk
  have hi : k/Q ≤ (lim-k%Q)/Q := by
    rw [Nat.le_div_iff_mul_le hq, mul_comm]
    have := Nat.mod_add_div k Q
    omega
  unfold across at h
  rw [if_pos (Nat.ble_eq.mpr hle)] at h
  have he := List.all_eq_true.mp h (k/Q) (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have rew : P*k+7 = P*(k%Q)+7+(P*Q)*(k/Q) := by
    calc
      _ = P*(k%Q+Q*(k/Q))+7 := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [rew]
  exact he

theorem opposite {P Q a k d : ℕ} (hq : 1 < Q) (ha : P*a%Q=1)
    (h : Q ∣ P*k+d) : k%Q = (Q-a*d%Q)%Q := by
  have hi : P*a ≡ 1 [MOD Q] := Eq.trans ha (Nat.mod_eq_of_lt hq).symm
  have he := (Nat.modEq_zero_iff_dvd.mpr h).mul_right a
  rw [Nat.zero_mul,show (P*k+d)*a=P*a*k+a*d by ring] at he
  have ht := hi.mul_right k
  rw [one_mul] at ht
  have h₀ := ((ht.symm.add_right (a*d)).trans he)
  apply Nat.ModEq.add_right_cancel (Nat.mod_modEq (a*d) Q).symm
  rw [Nat.sub_add_cancel (Nat.mod_lt (a*d) (by omega : 0 < Q)).le]
  exact h₀.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl Q)).symm

def interior (Q a lim : ℕ) : Prop :=
  420*lim+1 ≤ a*420%Q ∧ a*420%Q+420*lim+1 ≤ Q

theorem forward {P Q a k j lim : ℕ} (hq : 1 < Q) (ha : P*a%Q = 1)
    (h : P*k ≡ j [MOD Q]) (hj : j ∣ 420) (hk : k ≤ lim) :
    ¬interior Q a lim ∧ k%Q=a*j%Q := by
  constructor
  · intro bad
    obtain ⟨t,ht⟩ := hj
    have small : t ≤ 420 := Nat.le_of_dvd (by decide) ⟨j, ht.trans (mul_comm _ _)⟩
    have hw : P*(k*t) ≡ 420 [MOD Q] := by rw [← mul_assoc]; exact ht.symm ▸ h.mul_right t
    have hrec := PowerFour.recover hq ha hw
    rw [mul_comm 420 a] at hrec
    have hle := (Nat.mod_le (k*t) Q).trans (Nat.mul_le_mul hk small)
    rw [mul_comm lim] at hle
    have := bad.1
    omega
  rw [mul_comm a j]
  exact PowerFour.recover hq ha h

theorem backward {P Q a k j lim : ℕ} (hq : 1 < Q) (ha : P*a%Q = 1)
    (h : Q ∣ P*k+j) (hj : j ∣ 420) (hk : k ≤ lim) :
    ¬interior Q a lim ∧ k%Q=(Q-a*j%Q)%Q := by
  refine ⟨?_,opposite hq ha h⟩
  intro bad
  obtain ⟨t,ht⟩ := hj
  have small : t ≤ 420 := Nat.le_of_dvd (by decide) ⟨j, ht.trans (mul_comm _ _)⟩
  have hw : Q ∣ P*(k*t)+420 := by
    rw [← mul_assoc,ht,← add_mul]
    exact dvd_mul_of_dvd_left h _
  have hrec := opposite hq ha hw
  obtain ⟨b₁,b₂⟩ := bad
  rw [Nat.mod_eq_of_lt (by omega : Q - a*420%Q < Q)] at hrec
  have hle := (Nat.mod_le (k*t) Q).trans (Nat.mul_le_mul hk small)
  rw [mul_comm lim] at hle
  omega

theorem pair_test {P q k lim y : ℕ} {ps : List ℕ}
    (hl : 3 ≤ q) (hk : k ≤ lim) (hy : q^3 ∣ y)
    (ne : y ≠ P*k) (h₁ : y ≤ P*k+7) (h₂ : P*k ≤ y+7)
    (test : double P lim q ps = true) :
    localCheck true ps (P*k+7) (128 ||| (1 <<< (P*k+7-y))) = true := by
  let Q := q*q*q
  let a := inverse Q P
  have hQ : Q = q^3 := by unfold Q; ring
  rw [← hQ] at hy
  have hq : 1 < Q := hQ.symm ▸ lt_of_lt_of_le (by decide : 1 < 3^3) (Nat.pow_le_pow_left hl _)
  have near (j : ℕ) (jl : 1 ≤ j) (ju : j ≤ 7) :
      j ∈ ([1,2,3,4,5,6,7] : List ℕ) ∧ j ∣ 420 := by
    have xs : j ∈ ([1,2,3,4,5,6,7] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    exact ⟨xs,(show ∀ i ∈ ([1,2,3,4,5,6,7] : List ℕ), i ∣ 420 from by decide +kernel) j xs⟩
  unfold double at test
  rw [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,
    Nat.ble_eq,Nat.ble_eq] at test
  have ha : P*a%Q=1 := test.1
  rcases lt_or_gt_of_ne ne with l|l
  · obtain ⟨hj,hd⟩ := near (P*k-y) (by omega) (by omega)
    have hm : P*k ≡ P*k-y [MOD Q] := by
      symm
      rw [Nat.modEq_iff_dvd' (by omega)]
      rwa [show P*k-(P*k-y)=y by omega]
    obtain ⟨ni,ek⟩ := forward hq ha hm hd hk
    have ht := List.all_eq_true.mp (test.2.resolve_left ni) _ hj
    simp only [Bool.and_eq_true] at ht
    rw [show P*k+7-y=7+(P*k-y) by omega]
    apply across_sound hk (by omega : 0 < Q)
    rw [ek]
    exact ht.1
  obtain ⟨hj,hd⟩ := near (y-P*k) (by omega) (by omega)
  have hm : Q ∣ P*k+(y-P*k) := by rwa [Nat.add_sub_of_le l.le]
  obtain ⟨ni,ek⟩ := backward hq ha hm hd hk
  have ht := List.all_eq_true.mp (test.2.resolve_left ni) _ hj
  simp only [Bool.and_eq_true] at ht
  rw [show P*k+7-y=7-(y-P*k) by omega]
  apply across_sound hk (by omega : 0 < Q)
  rw [ek]
  exact ht.2

end Cubic
