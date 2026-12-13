import NearSteps

namespace Near

open BatchCube Cubic

def Joined (q : ℕ) (ps zs : List ℕ) : Prop :=
  ∀ p ∈ ps, q < p → ∀ x y : ℕ, p^3 ∣ x → q^3 ∣ y →
    x ≤ top → x ≠ y → x ≤ y+7 → y ≤ x+7 → x+7 ∈ zs

theorem address_sound {q code : ℕ} {ps xs zs : List ℕ}
    (lq : 3001 ≤ q)
    (safe : Safe xs) (test : addresses q (q^3) ps code xs = some zs) :
    Safe zs ∧ xs ⊆ zs ∧ Joined q ps zs := by
  induction ps generalizing code xs with
  | nil =>
    rw [addresses,Option.some.injEq] at test
    subst zs
    exact ⟨safe,fun _ h => h,by simp [Joined]⟩
  | cons p ps ih =>
    rw [addresses] at test
    split at test
    · rename_i lt
      obtain ⟨s,sub,join⟩ := ih safe test
      refine ⟨s,sub,?_⟩
      intro r hr l
      rcases List.mem_cons.mp hr with rfl|h
      · have := Nat.ble_eq.mp lt
        omega
      exact join _ h l
    rename_i nlt
    have lp : q < p := Nat.lt_of_not_ge (fun h => nlt (Nat.ble_eq.mpr h))
    let P := p^3
    let Q := q^3
    let a := code % 18446744073709551616
    let lim := top/P
    let u := code / 18446744073709551616
    have pl : 3001^3 ≤ P := Nat.pow_le_pow_left (lq.trans lp.le) _
    have ql : 3001^3 ≤ Q := Nat.pow_le_pow_left lq _
    dsimp only at test
    split at test
    · rename_i inv
      have ha : P*a%Q=1 := Nat.beq_eq.mp inv
      let extras := addAll P Q lim a 7 xs
      let ys := if Nat.ble (420*lim+1) (a*420%Q) && Nat.ble (a*420%Q+(420*lim+1)) Q
        then xs else extras
      have more : xs ⊆ ys ∧ Safe ys := by
        have k := all_bounds P Q lim a 7 xs
        unfold ys
        split
        · exact ⟨fun _ h => h,safe⟩
        exact ⟨k.1,k.2 safe⟩
      have t : addresses q Q ps u ys = some zs := by
        unfold ys
        split
        · rename_i good
          change (if Nat.ble (420*lim+1) (a*420%Q) && Nat.ble (a*420%Q+(420*lim+1)) Q
              then addresses q Q ps u xs else addresses q Q ps u extras) = some zs at test
          rwa [if_pos good] at test
        rename_i bad
        change (if Nat.ble (420*lim+1) (a*420%Q) && Nat.ble (a*420%Q+(420*lim+1)) Q
            then addresses q Q ps u xs else addresses q Q ps u extras) = some zs at test
        rwa [if_neg bad] at test
      obtain ⟨s,sub,join⟩ := ih more.2 t
      refine ⟨s,fun _ h => sub (more.1 h),?_⟩
      intro r hr l
      rcases List.mem_cons.mp hr with e|h
      · subst r
        intro x y dx dy upper ne d₁ d₂
        obtain ⟨k,eq⟩ := dx
        change x=P*k at eq
        subst x
        have kl : k ≤ lim := by
          have pos : 0 < P := by omega
          unfold lim
          rw [Nat.le_div_iff_mul_le pos,mul_comm]
          exact upper
        have hit := enter ha pl ql upper kl dy (Ne.symm ne) d₂ d₁ xs
        apply sub
        unfold ys
        split
        · rename_i good
          simp only [Bool.and_eq_true,Nat.ble_eq] at good
          exact (hit.1 ⟨good.1,by omega⟩).elim
        exact hit.2
      exact join _ h l
    cases test

def NearPair (p q : ℕ) (s : List ℕ) : Prop :=
  ∀ x y : ℕ, p^3 ∣ x → q^3 ∣ y →
    x ≤ top → x ≠ y → x ≤ y+7 → y ≤ x+7 → localCheck true s (x+7) 128 = true

theorem run_sound {ps s : List ℕ} {p q code : ℕ} (test : run s ps q code = true)
    (lq : 3001 ≤ q) (hp : p ∈ ps) (lt : q < p)
    (low : ∀ v ∈ s, 3 ≤ v) (len : s.length ≤ 8192) :
    NearPair p q s := by
  unfold run at test
  cases eq : addresses q (q^3) ps code [] with
  | none =>
    change (match addresses q (q^3) ps code [] with
      | none => false | some ys => allBatches s 256 ys) = true at test
    rw [eq] at test
    cases test
  | some ys =>
    have st : allBatches s 256 ys = true := by
      change (match addresses q (q^3) ps code [] with
        | none => false | some vs => allBatches s 256 vs) = true at test
      rw [eq] at test
      exact test
    obtain ⟨safe,_,joined⟩ := address_sound lq (by simp [Safe]) eq
    intro x y xp yq hx ne h1 h2
    exact every low len safe st (joined p hp lt x y xp yq hx ne h1 h2)

end Near
