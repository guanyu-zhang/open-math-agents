import ThreeSearch
import FourLogic

namespace Cubic

theorem bit {k j : ℕ} : (1 <<< k : ℕ).testBit j = true ↔ j = k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

theorem add_bit {k v j : ℕ} :
    (v ||| (1 <<< k)).testBit j = true ↔ v.testBit j = true ∨ j = k := by
  rw [Nat.testBit_or,Bool.or_eq_true,bit]

theorem paint_hit {ps : List ℕ} {u j v : ℕ} (hj : j ≤ 14)
    (h : v.testBit j = true ∨ ∃ p ∈ ps, 3 ≤ p ∧ p^3 ∣ u-j)
    (hu : j ≤ u) : (paint ps u v).testBit j = true := by
  induction ps generalizing v with
  | nil => simpa [paint] using h
  | cons p ps ih =>
    rw [paint]
    apply ih
    rcases h with h|⟨q,hq,hl,hd⟩
    · left
      split
      · exact add_bit.mpr (Or.inl h)
      exact h
    rcases List.mem_cons.mp hq with e|m
    · subst q
      have small : j < p^3 := lt_of_lt_of_le (by omega : j < 3^3) (Nat.pow_le_pow_left hl _)
      have heq : u%(p*p*p) = j := by
        have he := (Nat.modEq_iff_dvd' hu).mpr hd
        rw [show p*p*p = p^3 by ring]
        exact Eq.trans he.symm (Nat.mod_eq_of_lt small)
      rw [heq,if_pos (Nat.ble_eq.mpr hj)]
      exact Or.inl (add_bit.mpr (Or.inr rfl))
    exact Or.inr ⟨q,m,hl,hd⟩

def filled (v k d : ℕ) : Prop :=
  ∀ j : ℕ, k ≤ j → j < k+d → v.testBit j = true

def exceptOne (v k d e : ℕ) : Prop :=
  ∀ j : ℕ, k ≤ j → j < k+d → j ≠ e → v.testBit j = true

def exactStreak (v w d : ℕ) : Prop :=
  ∀ k : ℕ, filled v k d → w.testBit k = true

def looseStreak (v w d : ℕ) : Prop :=
  ∀ k e : ℕ, exceptOne v k d e → w.testBit k = true

theorem double_run {v w d : ℕ} (h : exactStreak v w d) :
    exactStreak v (twice w d) (d+d) := by
  intro k hh
  rw [twice,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
  constructor <;> apply h <;> intro i hi hu <;> apply hh <;> omega

theorem double_loose {v w z d : ℕ} (h : exactStreak v w d) (s : looseStreak v z d) :
    looseStreak v (relax w z d) (d+d) := by
  intro k e hh
  simp only [relax,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    Bool.or_eq_true,Bool.and_eq_true]
  rcases lt_or_ge e (k+d) with he|he
  · left
    refine ⟨s _ e ?_,h _ ?_⟩
    · intro j hl hu hj
      apply hh <;> omega
    · intro j hl hu
      apply hh <;> omega
  right
  refine ⟨h _ ?_,s _ e ?_⟩
  · intro j hl hu
    apply hh <;> omega
  · intro j hl hu hj
    apply hh <;> omega

theorem full_streak (v : ℕ) : exactStreak v (streak false v) 8 := by
  have h : exactStreak v v 1 := fun j hj => hj j le_rfl (by omega)
  exact double_run (double_run (double_run h))

theorem loose_streak (v : ℕ) : looseStreak v (streak true v) 8 := by
  have h : exactStreak v v 1 := fun j hj => hj j le_rfl (by omega)
  have h₂ : looseStreak v (v ||| v >>> 1) 2 := by
    intro k e hh
    rw [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
    by_cases eq : k = e
    · right; apply hh <;> omega
    left; apply hh <;> omega
  have h₄ := double_loose (double_run h) h₂
  exact double_loose (double_run (double_run h)) h₄

/-- The eight positions are numbered backwards from u, seven above the
central value. z is the unique integer in the run congruent to 8 mod 16. -/
theorem detects {n z u mask e : ℕ} {loose : Bool} {ps : List ℕ}
    (hu : n+7 ≤ u) (ht : u ≤ n+14)
    (hz : n ≤ z) (hz' : z ≤ n+7) (he : z%16 = 8)
    (hs : ∀ y : ℕ, n ≤ y → y ≤ n+7 → y ≠ z → (loose = true → y ≠ e) →
      mask.testBit (u-y) = true ∨ ∃ p ∈ ps, 3 ≤ p ∧ p^3 ∣ y)
    (check : localCheck loose ps u mask = true) : reject n = true := by
  let k := u-(n+7)
  let j := (u+8)%16
  let m := paint ps u mask ||| (1 <<< j)
  have hj : j=u-z := by unfold j; omega
  have mk (i : ℕ) (hl : k ≤ i) (hi : i < k+8) (hne : loose = true → i ≠ u-e) :
      m.testBit i = true := by
    unfold k at hl hi
    apply add_bit.mpr
    by_cases h : i=j
    · exact Or.inr h
    left
    apply paint_hit (by omega) _ (by omega)
    have hh := hs (u-i) (by omega) (by omega) (by omega)
      (fun hp => by have := hne hp; omega)
    rw [show u-(u-i)=i by omega] at hh
    exact hh
  have ok : (streak loose m).testBit k = true := by
    cases loose with
    | false => exact full_streak m k (fun i hl hi => mk i hl hi (by simp))
    | true => exact loose_streak m k (u-e) (fun i hl hi hi' => mk i hl hi (fun _ => hi'))
  have ne : streak loose m ≠ 0 := by
    intro h
    rw [h] at ok
    simp at ok
  have jn : j ≠ 15 := by omega
  have kn : k ∈ ([0,1,2,3,4,5,6,7] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold k
    omega
  change (Nat.beq j 15 || (Nat.beq (streak loose m) 0 ||
    [0,1,2,3,4,5,6,7].all (fun i => !(streak loose m).testBit i || reject (u-(i+7))))) = true at check
  simp only [Bool.or_eq_true,Nat.beq_eq,jn,ne,false_or,List.all_eq_true] at check
  have hh := check k kn
  simpa [ok,show u-(k+7)=n by unfold k; omega] using hh

end Cubic
