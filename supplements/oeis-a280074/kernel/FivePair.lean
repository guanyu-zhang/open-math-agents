import FiveLogic

namespace PowerFive

/-- An extra position with a third prime fixes the progression index
modulo its fifth power. Both signs for the distance occur. -/
theorem extend_sound {y s r k w : ℕ} {f : ℕ → ℕ → Bool} (hs : 0 < s)
    (h : extend y s r f = true)
    (hr : 11 ≤ r) (hd : r^5 ∣ w)
    (hw : w ≤ y+s*k+7) (hw' : y+s*k ≤ w+7)
    : ∃ a b i, 0 < b ∧ f a b = true ∧ y+s*k = a+b*i := by
  let R := r^5
  have hR : 1 < R := lt_of_lt_of_le (by decide : 1 < 11^5) (Nat.pow_le_pow_left hr 5)
  let j := y+s*k+7-w
  have hj : j < 15 := by unfold j; omega
  have hm : s*k ≡ j+R-(y+7)%R [MOD R] := by
    apply (Nat.mod_modEq (y+7) R).symm.add_left_cancel
    rw [Nat.add_sub_of_le (le_trans (Nat.mod_lt (y+7) (by omega : 0 < R)).le (by omega : R ≤ j+R))]
    rw [show y+7+s*k = j+w by unfold j; omega]
    exact ((Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl R)).symm).add_left j
  simp only [extend, Nat.beq_eq,
    Bool.and_eq_true, List.all_eq_true] at h
  have he := recover hR h.1 hm
  have hh := h.2 j (List.mem_range.mpr hj)
  rw [← he] at hh
  have ht : y+s*k = y+s*(k%R) + s*R*(k/R) := by
    calc
      y+s*k = y+s*(k%R+R*(k/R)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  exact ⟨_,_,_,Nat.mul_pos hs (by omega : 0 < R),hh,ht⟩

def closeBase (r y : ℕ) : Prop :=
  ∃ w : ℕ, r^5 ∣ w ∧ w ≤ y+7 ∧ y ≤ w+7

def extra (p q y : ℕ) : Prop :=
  ∃ r b : ℕ, r.Prime ∧ b.Prime ∧ 13 ≤ r ∧ 11 ≤ b ∧
    r < p ∧ r < q ∧ b < r ∧ closeBase r y ∧ closeBase b y

theorem branch_sound {p q y s k : ℕ} (hs : 0 < s)
    (h : branch p q y s = true) (hu : y+s*k ≤ top)
    (hn : nearby (y+s*k) = true) (hx : extra p q (y+s*k)) : False := by
  obtain ⟨r,b,pr,pb,lr,lb,rp,rq,br,⟨v,vd,v₁,v₂⟩,⟨w,wd,w₁,w₂⟩⟩ := hx
  unfold branch at h
  split at h
  · rename_i hc
    have hPQ := Nat.ble_eq.mp hc
    have mr : r < 100 := by
      by_contra! g
      have : 101*101 ≤ p*q := Nat.mul_le_mul (by omega) (by omega)
      omega
    have xr : ∀ n < 100, 13 ≤ n → Nat.Prime n → n ∈ thirds := by decide +kernel
    have hr := List.all_eq_true.mp h r (xr r mr lr pr)
    simp only [Bool.or_eq_true, Nat.ble_eq, not_le.mpr rp, not_le.mpr rq, false_or] at hr
    obtain ⟨a,c,j,pc,hc₁,he⟩ := extend_sound hs hr (by omega) vd v₁ v₂
    rw [he] at hu hn w₁ w₂
    unfold middle at hc₁
    split at hc₁
    · rename_i hT
      have hPQR := Nat.ble_eq.mp hT
      have mb : b < 23 := by
        by_contra! g
        have : 25*25*24 ≤ p*q*r :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        omega
      have xb : ∀ n < 23, 11 ≤ n → Nat.Prime n → n ∈ fourths := by decide +kernel
      have hh := List.all_eq_true.mp hc₁ b (xb b mb lb pb)
      simp only [Bool.or_eq_true, Nat.ble_eq, not_le.mpr br, false_or] at hh
      obtain ⟨a',c',j',pc',hk,he'⟩ := extend_sound pc hh lb wd w₁ w₂
      rw [he'] at hu hn
      exact sweep_sound pc' hk hu hn
    · exact sweep_sound pc hc₁ hu hn
  · exact sweep_sound hs h hu hn

theorem pair_sound {p q x y : ℕ} (hp : 17 ≤ p) (hq : 17 ≤ q)
    (h : pair p q = true) (hx : p^5 ∣ x) (hy : q^5 ∣ y)
    (lt : x < y) (gap : y ≤ x+7) (hu : y ≤ top) (hN : nearby y = true)
    (hxtra : extra p q y) : False := by
  let d := y-x
  have hd : d ∈ ([1,2,3,4,5,6,7] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    unfold d
    omega
  have hm : 1 < p^5 := lt_of_lt_of_le (by decide : 1 < 17^5) (Nat.pow_le_pow_left hp 5)
  have hmod : y ≡ d [MOD p^5] := by
    symm
    rw [Nat.modEq_iff_dvd' (by unfold d; omega)]
    rwa [show y-d=x by unfold d; omega]
  simp only [pair,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true] at h
  have htest := h.2 d hd
  obtain ⟨k,hk⟩ := hy
  rw [hk] at hmod
  have hr := recover hm h.1 hmod
  have he : y = q^5*(inv p q*d%p^5) + (p^5*q^5)*(k/p^5) := by
    rw [mul_comm (inv p q) d, ← hr]
    calc
      y = q^5*(k%p^5+p^5*(k/p^5)) := by rw [Nat.mod_add_div, hk]
      _ = _ := by ring
  rw [he] at hu hN hxtra
  have hpos : 0 < p^5*q^5 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have ht : q^5*(inv p q*d%p^5) ≤ top := by omega
  have hble := Nat.ble_eq.mpr ht
  rw [hble] at htest
  exact branch_sound hpos htest hu hN hxtra

end PowerFive
