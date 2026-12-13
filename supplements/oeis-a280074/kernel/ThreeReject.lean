import ThreeSearch
import FourCovers
import Census

namespace Cubic

theorem not_square {r : ℕ} (h : nonSquare r = true) (v : ℕ) (hv : 1 < v) :
    r ≠ v^2 := by
  simp only [nonSquare, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  intro he
  let a := rootStep 48 r (2^38)
  rcases h with h|⟨l,u⟩
  · have : 2^2 ≤ v^2 := Nat.pow_le_pow_left hv 2
    omega
  · rcases le_or_gt v a with h|h
    · have h₁ : r ≤ a*a := he.trans_le (by rw [← pow_two]; exact Nat.pow_le_pow_left h 2)
      unfold a at h₁
      omega
    · have h₁ : (a+1)*(a+1) ≤ r := by rw [he,← pow_two]; exact Nat.pow_le_pow_left h 2
      unfold a at h₁
      omega

theorem passed {r b f : ℕ} (lo : 1 ≤ b) (ns : nonSquare r = true)
    (hf : roughTest f r (b+1) = true) : CubeCensus.passes b r := by
  refine ⟨not_square ns,?_⟩
  intro d hd hu
  have step (k j : ℕ) (hl : j ≤ d) (h : roughTest k r j = true) :
      ¬d^2 ∣ r ∧ ∀ v : ℕ, 1 < v → r ≠ d*v^2 := by
    induction k generalizing j with
    | zero =>
      have hbad : r+1 ≤ j*j*j := Nat.ble_eq.mp h
      have hle := Nat.pow_le_pow_left hl 3
      simp only [pow_succ, pow_zero, one_mul] at hle hu
      omega
    | succ k ih =>
      rw [roughTest, Bool.or_eq_true] at h
      rcases h with h|h
      · have hbad : r+1 ≤ j*j*j := Nat.ble_eq.mp h
        have hle := Nat.pow_le_pow_left hl 3
        simp only [pow_succ, pow_zero, one_mul] at hle hu
        omega
      rw [Bool.and_eq_true] at h
      rcases hl.eq_or_lt with rfl|l
      · have tst := h.1
        simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
          beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at tst
        constructor
        · intro hdv
          rw [pow_two] at hdv
          obtain ⟨t,et⟩ := hdv
          rw [mul_assoc] at et
          have dvd : j ∣ r := ⟨_,et⟩
          have hh := (tst.resolve_left (not_not_intro dvd)).1
          rw [et,Nat.mul_div_cancel_left _ (by omega : 0 < j)] at hh
          exact hh (dvd_mul_right j t)
        · intro v hv eq
          have dvd : j ∣ r := ⟨_,eq⟩
          have hh := (tst.resolve_left (not_not_intro dvd)).2
          exact not_square hh v hv (by rw [eq,Nat.mul_div_cancel_left _ (by omega : 0 < j)])
      · exact ih _ l h.2
  exact step f (b+1) hd hf

def smooth (M B : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → (q ∣ M ↔ q ≤ B) ∧ ¬q^2 ∣ M

theorem certifySmooth {M B : ℕ} {xs : List ℕ}
    (h : PowerFour.covers M xs = true) (hm : M ∣ B.factorial)
    (hc : ∀ p : ℕ, p.Prime → 17 ≤ p → p ≤ B → p ∈ xs) : smooth M B := by
  intro p hp
  have le (v : p ∣ M) : p ≤ B := by
    by_contra! ht
    exact hp.coprime_iff_not_dvd.mp (hp.coprime_factorial_of_lt ht) (v.trans hm)
  have inc (u : p ≤ B) : p ∣ M ∧ ¬p^2 ∣ M := by
    have hh : p ∈ [2,3,5,7,11,13] ++ xs := by
      rcases lt_or_ge p 17 with l|l
      · exact List.mem_append.mpr (Or.inl (PowerFour.smallPrime hp l))
      exact List.mem_append.mpr (Or.inr (hc p hp l u))
    have k := List.all_eq_true.mp h p hh
    change (Nat.beq (M%p) 0 && !Nat.beq (M%(p*p)) 0) = true at k
    simpa only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq,
      ← Nat.dvd_iff_mod_eq_zero, pow_two] using k
  exact ⟨⟨le,fun u => (inc u).1⟩,fun he => (inc (le (dvd_trans
    (dvd_pow_self _ (by decide : 2 ≠ 0)) he))).2 he⟩

theorem peel {p M t a u b v c r : ℕ} (hp : p.Prime) (ha : a ∣ M)
    (hb : b ∣ M) (hc : c ∣ M) (h₁ : t=a*u) (h₂ : u=b*v) (h₃ : v=c*r)
    (ht : p^2 ∣ t) (he : ¬ p^3 ∣ t)
    (ga : a=Nat.gcd t M) (gb : b=Nat.gcd u M) (dv : b ∣ c)
    (hs : ¬ p^2 ∣ M) : ¬ p ∣ M ∧ p^2 ∣ r := by
  have hn : ¬ p ∣ M := by
    intro hd
    have hpa : p ∣ a := ga.symm ▸ Nat.dvd_gcd
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans ht) hd
    obtain ⟨x,hx⟩ := show p ∣ a from hpa
    have hpx : ¬ p ∣ x := by
      intro hm
      apply hs
      apply dvd_trans _ ha
      rw [hx,pow_two]
      exact Nat.mul_dvd_mul_left _ hm
    have hpu : p ∣ x*u := by
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [← mul_assoc,← hx,← h₁,← pow_two]
      exact ht
    have hpb : p ∣ b := gb.symm ▸ Nat.dvd_gcd ((hp.dvd_mul.mp hpu).resolve_left hpx) hd
    apply he
    rw [h₁,h₂,h₃,show p^3=p*(p*p) by ring]
    exact Nat.mul_dvd_mul hpa (Nat.mul_dvd_mul hpb
      ((hpb.trans dv).trans (dvd_mul_right _ _)))
  have strip (z k w : ℕ) (hk : k ∣ M) (hz : z=k*w) (ht : p^2 ∣ z) : p^2 ∣ w := by
    have co := (hp.coprime_iff_not_dvd.mpr (fun h => hn (h.trans hk))).pow_left 2
    exact co.dvd_of_dvd_mul_left (hz ▸ ht)
  exact ⟨hn,strip v c r hc h₃ (strip u b v hb h₂ (strip t a u ha h₁ ht))⟩

theorem noTwo_sound {M B f t p : ℕ} (hM : smooth M B) (hB : 1 ≤ B)
    (h : noTwo M B f t = true) (ht : t ≠ 0) (hp : p.Prime) (he : t.factorization p = 2) :
    False := by
  let a := t.gcd M
  let u := t/a
  let b := u.gcd M
  let v := u/b
  let c := v.gcd M
  let r := v/c
  change (c%b == 0 && roughTest f r (B+1) && Nat.gcd r M == 1 && nonSquare r) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] at h
  have h₁ : t=a*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left t M)).symm
  have h₂ : u=b*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u M)).symm
  have h₃ : v=c*r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v M)).symm
  have hsq : p^2 ∣ t := (hp.pow_dvd_iff_le_factorization ht).mpr he.ge
  have hcu : ¬p^3 ∣ t := by rw [hp.pow_dvd_iff_le_factorization ht]; omega
  have hh := peel hp (Nat.gcd_dvd_right t M) (Nat.gcd_dvd_right u M)
    (Nat.gcd_dvd_right v M) h₁ h₂ h₃ hsq hcu rfl rfl h.1.1.1 (hM p hp).2
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro hr; rw [h₁,h₂,h₃,hr] at ht; simp at ht)
  apply CubeCensus.squareFree hr _ (passed hB h.2 h.1.1.2) p hp.one_lt hh.2
  intro d hd hdiv
  by_contra! bad
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd hd.ne'
  have qM := (hM q pq).1.mpr ((Nat.le_of_dvd (by omega) dq).trans bad)
  have hq : q ∣ 1 := h.1.2 ▸ Nat.dvd_gcd (dq.trans hdiv) qM
  exact pq.ne_one (Nat.eq_one_of_dvd_one hq)

end Cubic
