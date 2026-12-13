import NearProof

namespace Second
open Cubic Near

theorem one_mem {P Q k lim : ℕ} (lp : 9000000^3 ≤ P*Q) (lq : 1 < Q)
    (le : P*k ≤ top) (bound : k ≤ lim) (xs : List ℕ) :
    P*k+7 ∈ addOne P Q lim (k%Q) xs := by
  have pq : 0 < Q := by omega
  have lt : k/Q < 22 := by
    by_contra! bad
    have hk := Nat.mul_le_mul_left P ((Nat.le_div_iff_mul_le pq).mp bad)
    rw [mul_left_comm] at hk
    unfold top at *
    omega
  have eq : P*k=P*(k%Q)+P*Q*(k/Q) := by
    rw [mul_assoc,← mul_add,Nat.mod_add_div]
  unfold addOne
  rw [if_pos (Nat.ble_eq.mpr ((Nat.mod_le _ _).trans bound))]
  rw [eq] at le ⊢
  exact progress_mem lt le xs

theorem all_mem {P Q k lim a j t : ℕ} (lp : 9000000^3 ≤ P*Q) (lq : 1 < Q)
    (le : P*k ≤ top) (bound : k ≤ lim) (lo : 1 ≤ j) (hi : j ≤ t)
    (eq : k%Q = a*j%Q ∨ k%Q = (Q-a*j%Q)%Q) (xs : List ℕ) :
    P*k+7 ∈ addAll P Q lim a t xs := by
  induction t generalizing xs with
  | zero => omega
  | succ t ih =>
    rw [addAll]
    by_cases hj : j=t+1
    · subst j
      let r := a*(t+1)%Q
      let v := addOne P Q lim ((Q-r)%Q) xs
      apply (all_bounds P Q lim a t (addOne P Q lim r v)).1
      rcases eq with e|e
      · have test := one_mem lp lq le bound v
        rw [e] at test
        exact test
      apply (one_bounds P Q lim r v).1
      have test := one_mem lp lq le bound xs
      rw [e] at test
      exact test
    exact ih (by omega) _

theorem enter {P Q k y lim a : ℕ} (inv : P*a%Q = 1) (lp : 9000000^3 ≤ P*Q)
    (lq : 1 < Q) (le : P*k ≤ top) (bound : k ≤ lim) (div : Q ∣ y)
    (ne : y ≠ P*k) (d1 : y ≤ P*k+7) (d2 : P*k ≤ y+7) (xs : List ℕ) :
    ¬ interior Q a lim ∧ P*k+7 ∈ addAll P Q lim a 7 xs := by
  have hq : 1 < Q := by omega
  have d (j : ℕ) (l : 1 ≤ j) (u : j ≤ 7) : j ∣ 420 := by
    have hj : j ∈ ([1,2,3,4,5,6,7] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    exact (show ∀ i ∈ ([1,2,3,4,5,6,7] : List ℕ), i ∣ 420 from by decide +kernel) _ hj
  rcases lt_or_gt_of_ne ne with l|l
  · have hm : P*k ≡ P*k-y [MOD Q] := by
      symm
      rw [Nat.modEq_iff_dvd' (by omega)]
      rwa [show P*k-(P*k-y)=y by omega]
    obtain ⟨no,eq⟩ := forward hq inv hm (d _ (by omega) (by omega)) bound
    exact ⟨no,all_mem (j:=P*k-y) lp lq le bound (by omega) (by omega) (Or.inl eq) xs⟩
  have hm : Q ∣ P*k+(y-P*k) := by rwa [Nat.add_sub_of_le l.le]
  obtain ⟨no,eq⟩ := backward hq inv hm (d _ (by omega) (by omega)) bound
  exact ⟨no,all_mem (j:=y-P*k) lp lq le bound (by omega) (by omega) (Or.inr eq) xs⟩

def Joined (q : ℕ) (ps zs : List ℕ) : Prop :=
  ∀ p ∈ ps, q < p → 9000000 ≤ p*q → ∀ x y : ℕ, p^3 ∣ x → q^3 ∣ y →
    x ≤ top → x ≠ y → x ≤ y+7 → y ≤ x+7 → x+7 ∈ zs

theorem address_sound {q code : ℕ} {ps xs zs : List ℕ}
    (lq : 3 ≤ q)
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
      intro r hr l minProd
      rcases List.mem_cons.mp hr with rfl|h
      · have := Nat.ble_eq.mp lt
        omega
      exact join _ h l minProd
    rename_i nlt
    have lp : q < p := Nat.lt_of_not_ge (fun h => nlt (Nat.ble_eq.mpr h))
    let P := p^3
    let Q := q^3
    let a := code % 18446744073709551616
    let lim := top/P
    let u := code / 18446744073709551616
    have ql : 1 < Q := lt_of_lt_of_le (by decide : 1 < 3^3) (Nat.pow_le_pow_left lq _)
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
      intro r hr l minProd
      rcases List.mem_cons.mp hr with e|h
      · subst r
        intro x y dx dy upper ne d₁ d₂
        obtain ⟨k,eq⟩ := dx
        change x=P*k at eq
        subst x
        have kl : k ≤ lim := by
          have pos : 0 < P := pow_pos (by omega : 0 < p) _
          unfold lim
          rw [Nat.le_div_iff_mul_le pos,mul_comm]
          exact upper
        have pl : 9000000^3 ≤ P*Q := by rw [← mul_pow]; exact Nat.pow_le_pow_left minProd _
        have hit := enter ha pl ql upper kl dy (Ne.symm ne) d₂ d₁ xs
        apply sub
        unfold ys
        split
        · rename_i good
          simp only [Bool.and_eq_true,Nat.ble_eq] at good
          exact (hit.1 ⟨good.1,by omega⟩).elim
        exact hit.2
      exact join _ h l minProd
    cases test

theorem run_sound {ps s : List ℕ} {p q code : ℕ} (test : run s ps q code = true)
    (lq : 3 ≤ q) (hp : p ∈ ps) (lt : q < p)
    (big : 9000000 ≤ p*q) (low : ∀ v ∈ s, 3 ≤ v) (len : s.length ≤ 8192) :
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
    exact every low len safe st (joined p hp lt big x y xp yq hx ne h1 h2)

end Second
