import VectorArithmetic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace BatchCube

open Cubic

def allBack (v w d : ℕ) : Prop :=
  ∀ k, w.testBit k = true → filled v k d

def someBack (v w d : ℕ) : Prop :=
  ∀ k, w.testBit k = true → ∃ e, exceptOne v k d e

theorem twiceBack {v w d : ℕ} (h : allBack v w d) :
    allBack v (twice w d) (d+d) := by
  intro k ht
  rw [twice,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at ht
  intro j l u
  by_cases t : j < k+d
  · exact h _ ht.1 j l t
  exact h _ ht.2 j (by omega) (by omega)

theorem relaxBack {v w z d : ℕ} (h : allBack v w d) (s : someBack v z d) :
    someBack v (relax w z d) (d+d) := by
  intro k ht
  simp only [relax,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    Bool.or_eq_true,Bool.and_eq_true] at ht
  rcases ht with ⟨hz,hw⟩|⟨hw,hz⟩
  · obtain ⟨e,he⟩ := s _ hz
    refine ⟨e,?_⟩
    intro j l u ne
    by_cases t : j < k+d
    · exact he j l t ne
    exact h _ hw j (by omega) (by omega)
  obtain ⟨e,he⟩ := s _ hz
  refine ⟨e,?_⟩
  intro j l u ne
  by_cases t : j < k+d
  · exact h _ hw j l t
  exact he j (by omega) (by omega) ne

theorem streakBack (v : ℕ) : someBack v (streak true v) 8 := by
  have h : allBack v v 1 := by
    intro k hh j l u
    rwa [show j=k by omega]
  have z : someBack v (v ||| v >>> 1) 2 := by
    intro k hh
    rw [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hh
    rcases hh with e|e
    · exact ⟨k+1,fun j l u ne => by rwa [show j=k by omega]⟩
    exact ⟨k,fun j l u ne => by rwa [show j=1+k by omega]⟩
  exact relaxBack (twiceBack (twiceBack h)) (relaxBack (twiceBack h) z)

def covers (v : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i, v.testBit i = true → i ∈ s

theorem extend {v : ℕ} {s : Finset ℕ} (h : covers v s) (j : ℕ) :
    covers (v ||| (1 <<< j)) (insert j s) := by
  intro i hi
  rw [add_bit] at hi
  rw [Finset.mem_insert]
  exact hi.elim (fun t => .inr (h i t)) Or.inl

theorem paintCover {y : ℕ} (hy : y < err) {ps : List ℕ}
    (low : ∀ q ∈ ps, 3 ≤ q) {v : ℕ} {s : Finset ℕ} (h : covers v s) :
    ∃ t : Finset ℕ, covers (paint ps y v) t ∧ t.card*b ≤ s.card*b + score y ps := by
  induction ps generalizing v s with
  | nil => exact ⟨s,h,by simp [score]⟩
  | cons q ps ih =>
    have hh : ∀ v₁ ∈ ps, 3 ≤ v₁ := fun t ht => low t (List.mem_cons_of_mem q ht)
    have sc : score y (q::ps) = weight q y + score y ps := by simp [score]
    rw [paint,sc]
    split
    · rename_i hit
      have he := weight_hit hy (low _ (List.mem_cons_self ..)) (Nat.ble_eq.mp hit)
      obtain ⟨t,h₁,h₂⟩ := ih hh (extend h (y%(q*q*q)))
      have le := Nat.mul_le_mul_right b (Finset.card_insert_le (y%(q*q*q)) s)
      rw [add_mul,one_mul] at le
      exact ⟨t,h₁,by omega⟩
    obtain ⟨t,h₁,h₂⟩ := ih hh h
    exact ⟨t,h₁,by omega⟩

theorem rare {v : ℕ} {s : Finset ℕ} (h : covers v s) (few : s.card < 7) :
    streak true v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  by_contra! ne
  obtain ⟨e,he⟩ := streakBack v k (by simpa using ne)
  have sub : (Finset.Icc k (k+7)).erase e ⊆ s := by
    intro j hj
    obtain ⟨nj,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj'
    exact h j (he j l (by omega) nj)
  have le := Finset.card_le_card sub
  have lo : (Finset.Icc k (k+7)).card-1 ≤ ((Finset.Icc k (k+7)).erase e).card :=
    Finset.pred_card_le_card_erase
  rw [Nat.card_Icc] at lo
  omega

theorem quick {y : ℕ} (hy : y < err) {ps : List ℕ} (low : ∀ q ∈ ps, 3 ≤ q)
    (few : score y ps < 5*b) : localCheck true ps y 128 = true := by
  have h : covers 128 {7} := by
    intro i hi
    change (1 <<< 7 : ℕ).testBit i = true at hi
    exact Finset.mem_singleton.mpr (bit.mp hi)
  obtain ⟨t,ht,le⟩ := paintCover hy low h
  rw [Finset.card_singleton,one_mul] at le
  have lt : t.card < 6 := by
    by_contra! bad
    have gt := Nat.mul_le_mul_right b bad
    omega
  let j := (y+8)%16
  have gj := Finset.card_insert_le j t
  have hz := rare (extend ht j) (by omega)
  unfold localCheck window
  dsimp only
  rw [hz]
  simp

end BatchCube
