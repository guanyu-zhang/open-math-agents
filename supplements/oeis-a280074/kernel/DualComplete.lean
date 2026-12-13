import DualSteps
import HighResult

namespace Dual
open Cubic BigPair BatchCube

theorem certificate {k Q : ℕ} {f g : ℕ → ℕ} (hf : ∀ m < k, f m < 2^21)
    (hg : ∀ m < k, g m < cut) (lo : 1 < Q) (hi : Q < cut)
    (check : let w := product (unitVec k) (vec k f) (vec k g)+(Q-1)*unitVec k
             w = ((w/Q &&& ((cut-1)*unitVec k))*Q)) :
    ∀ i < k, f i^3*g i%Q=1 := by
  let w := product (unitVec k) (vec k f) (vec k g)+(Q-1)*unitVec k
  let v := fun i => digit (w/Q) i%cut
  have ev : w = vec k (fun i => v i * Q) := by
    change w = ((w/Q &&& ((cut-1)*unitVec k))*Q) at check
    exact check.trans (by rw [clip,vec_mul])
  have ew : w = vec k (fun i => f i^3*g i+(Q-1)) := by
    unfold w
    rw [triple hf hg,broadcast,vec_add]
  have bv : bounded k (fun i => v i*Q) := by
    intro i _
    have h : v i ≤ cut := (Nat.mod_lt _ (by decide : 0 < cut)).le
    exact (Nat.mul_le_mul h hi.le).trans_lt (by decide : cut*cut < stride)
  have bw : bounded k (fun i => f i^3*g i+(Q-1)) := by
    intro i im
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left (hf i im).le 3) (hg i im).le
    exact (Nat.add_le_add h ((Nat.sub_le _ _).trans hi.le)).trans_lt
      (by decide : (2^21)^3*cut+cut < stride)
  intro i im
  exact inverse_ok (t:=v i) lo ((vec_digit bw im).symm.trans
    ((congrArg (fun z => digit z i) (ew.symm.trans ev)).trans (vec_digit bv im)))

theorem collision {P Q x y a : ℕ} (inv : P*a%Q=1) (div : Q ∣ y)
    (lo : 7 < Q) (ne : x ≠ y) (h : P ∣ x) (lt : x ≤ y+7) (gt : y ≤ x+7)
    (wide : 9000000^3 ≤ P*Q) (upper : x ≤ top) :
    ∃ j r t, 1 ≤ j ∧ j ≤ 7 ∧ (r=a*j%Q ∨ r=Q-a*j%Q) ∧ t < 22 ∧
      P*r+P*Q*t=x := by
  obtain ⟨u,rfl⟩ := h
  have short : u/Q < 22 := by
    by_contra! bad
    have hk := Nat.mul_le_mul_left P ((Nat.le_div_iff_mul_le (by omega : 0 < Q)).mp bad)
    rw [mul_left_comm] at hk
    unfold top at *
    omega
  have decomp : P*(u%Q)+P*Q*(u/Q)=P*u := by
    rw [mul_assoc,← mul_add,Nat.mod_add_div]
  have big : 1 < Q := by omega
  rcases lt_or_gt_of_ne ne with l|l
  · let j := y-P*u
    have jpos : 0 < j := by unfold j; omega
    have js : j ≤ 7 := by unfold j; omega
    have d : Q ∣ P*u+j := by unfold j; rwa [Nat.add_sub_of_le l.le]
    have eq := opposite big inv d
    have nz : a*j%Q ≠ 0 := by
      intro z
      have t : P*a*j%Q=0 := Nat.mod_eq_zero_of_dvd (by
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero z) _)
      rw [Nat.mul_mod,inv,one_mul,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : j < Q)] at t
      omega
    rw [Nat.mod_eq_of_lt (by omega : Q-a*j%Q < Q)] at eq
    exact ⟨j,u%Q,u/Q,jpos,js,Or.inr eq,short,decomp⟩
  have hm : P*u ≡ P*u-y [MOD Q] := by
    symm
    rw [Nat.modEq_iff_dvd' (by omega)]
    rwa [show P*u-(P*u-y)=y by omega]
  have eq := PowerFour.recover big inv hm
  rw [mul_comm (P*u-y) a] at eq
  exact ⟨P*u-y,u%Q,u/Q,by omega,by omega,Or.inl eq,short,decomp⟩

theorem passed {k q data i : ℕ} {f : ℕ → ℕ} {ps : List ℕ}
    (hf : ∀ j < k, f j < 2^21)
    (tested : test k (vec k f) q data ps = true)
    (hi : i < k) (hq : 3 ≤ q) (uq : q ≤ 3000)
    (big : 9000000 ≤ f i*q)
    (low : ∀ p ∈ ps, 3 ≤ p) (size : ps.length ≤ 8192) :
    Near.NearPair (f i) q ps := by
  let Q := q^3
  let a := data &&& ((cut-1)*unitVec k)
  let g := fun j => digit data j % cut
  let w := product (unitVec k) (vec k f) (unitVec k)*Q
  let v := product (unitVec k) (vec k f) a + (Q-1)*unitVec k
  have lo : 7 < Q := lt_of_lt_of_le (by decide : 7 < 3^3) (Nat.pow_le_pow_left hq 3)
  have hu : Q ≤ 2^35 := (Nat.pow_le_pow_left uq 3).trans (by decide)
  have hg : ∀ j < k, g j < cut := fun _ _ => Nat.mod_lt _ (by decide)
  have ca : a = vec k g := clip data k
  have cw : w = vec k (fun t => f t^3*Q) := by
    have hc := triple (g:=fun _ => 1) hf (fun _ _ => by decide)
    rw [← vec_unit] at hc
    unfold w
    rw [hc,vec_mul]
    exact vec_ext (fun _ _ => by simp)
  change (Nat.ble k 8192 && Nat.beq v (((v/Q) &&& ((cut-1)*unitVec k))*Q) &&
      around (unitVec k) (vec k f) a Q w ps 7) = true at tested
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at tested
  have c := tested.1.2
  unfold v at c
  rw [ca] at c
  have ha := certificate hf hg (by omega : 1 < Q) (hu.trans_lt (by decide : 2^35 < cut)) c i hi
  have done := tested.2
  rw [ca,cw] at done
  intro x y dx dy xt ne d₁ d₂
  have wide : 9000000^3 ≤ f i^3*Q := by
    unfold Q
    rw [← mul_pow]
    exact Nat.pow_le_pow_left big _
  obtain ⟨j,r,t,lj,hj,cc,lt,eq⟩ := collision ha dy lo ne dx d₁ d₂ wide xt
  rw [← eq] at xt ⊢
  exact level hi tested.1.1 low size hf hg (by omega) hu done lj hj le_rfl r t cc lt xt

end Dual
