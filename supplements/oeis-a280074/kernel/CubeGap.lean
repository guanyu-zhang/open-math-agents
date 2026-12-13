import CubeProof

namespace CubeGap

theorem wide {m a b s : ℕ} (hlt : a < b) (hb : 2000000*s ≤ b) :
    m*a^3 + m*2000000^2*s^2 ≤ m*b^3 := by
  have h : a^3+(2000000*s)^2 ≤ b^3 := by
    have ht : a^3 ≤ a*b^2 := by
      rw [show a^3=a*a^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le _)
    calc
      _ ≤ a*b^2+b^2 := Nat.add_le_add ht (Nat.pow_le_pow_left hb _)
      _ = (a+1)*b^2 := by ring
      _ ≤ b*b^2 := Nat.mul_le_mul_right _ hlt
      _ = b^3 := by ring
  simpa only [mul_pow, mul_add, mul_assoc] using Nat.mul_le_mul_left m h

theorem impossible {p q m n code : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (lp : 2000000 < p) (lq : 2000000 < q) (uq : q < 16000000)
    (h₁ : m*p^3 ≤ n*q^3+7) (h₂ : n*q^3 ≤ m*p^3+7)
    (hc : verify m n code = true) : False := by
  let r := code%1099511627776
  let s := code/1099511627776
  let e := (m*r^3-n*s^3)+(n*s^3-m*r^3)
  simp only [verify, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
  change ((1 ≤ s ∧ Nat.gcd r s = 1) ∧ ((s ≤ 2000000 ∨ 16000000 ≤ s) ∨ 8 ≤ e)) ∧
    e*16000000^3+7*s^3+1 ≤ m*2000000^2*s^2 at hc
  obtain ⟨⟨⟨hs,hg⟩,size⟩,hb⟩ := hc
  have ha : 2000000*s ≤ p*s := Nat.mul_le_mul_right _ lp.le
  have hf := Nat.mul_le_mul_left e (Nat.pow_le_pow_left uq.le 3)
  have fwd : m*(p*s)^3 ≤ m*(q*r)^3 + (e*16000000^3+7*s^3) := by
    have eq : n*s^3 ≤ m*r^3 + e := by unfold e; omega
    calc
      _ = m*p^3*s^3 := by ring
      _ ≤ (n*q^3+7)*s^3 := Nat.mul_le_mul_right _ h₁
      _ = (n*s^3)*q^3+7*s^3 := by ring
      _ ≤ (m*r^3+e)*q^3+7*s^3 := Nat.add_le_add_right (Nat.mul_le_mul_right _ eq) _
      _ = m*(q*r)^3 + (e*q^3+7*s^3) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add_right hf _) _
  have bwd : m*(q*r)^3 ≤ m*(p*s)^3 + (e*16000000^3+7*s^3) := by
    have eq : m*r^3 ≤ n*s^3+e := by unfold e; omega
    calc
      _ = m*r^3*q^3 := by ring
      _ ≤ (n*s^3+e)*q^3 := Nat.mul_le_mul_right _ eq
      _ = n*q^3*s^3+e*q^3 := by ring
      _ ≤ (m*p^3+7)*s^3+e*16000000^3 := Nat.add_le_add (Nat.mul_le_mul_right _ h₂) hf
      _ = _ := by ring
  have eq : p*s = q*r := by
    rcases lt_trichotomy (p*s) (q*r) with h|h|h
    · have hw := wide (m:=m) h (ha.trans h.le)
      omega
    · exact h
    · have hw := wide (m:=m) h ha
      omega
  have qs : q ∣ s :=
    ((Nat.coprime_primes hq hp).mpr ne.symm).dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_right _ _)
  have sq : s ∣ q :=
    (show Nat.Coprime r s from hg).symm.dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_left _ _)
  have se := Nat.dvd_antisymm sq qs
  have re : r = p := by
    rw [se,mul_comm p] at eq
    exact (Nat.eq_of_mul_eq_mul_left hq.pos eq).symm
  unfold e at size
  rw [se,re] at size
  omega

end CubeGap
