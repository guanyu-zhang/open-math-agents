import NearVotes

namespace Near

open Cubic BatchCube

def Safe (ys : List ℕ) : Prop := ∀ y ∈ ys, y < err

theorem progress_bounds (s k x : ℕ) (xs : List ℕ) :
    xs ⊆ progress s k x xs ∧ (Safe xs → Safe (progress s k x xs)) := by
  induction k generalizing x xs with
  | zero => exact ⟨fun _ h => h,id⟩
  | succ k ih =>
    rw [progress]
    split
    · rename_i h
      have t := ih (x+s) ((x+7)::xs)
      constructor
      · intro y hy
        exact t.1 (List.mem_cons_of_mem _ hy)
      intro safe
      apply t.2
      intro y hy
      rcases List.mem_cons.mp hy with eq|mem
      · rw [eq]
        have le := Nat.ble_eq.mp h
        unfold err top at *
        omega
      exact safe _ mem
    exact ⟨fun _ h => h,id⟩

theorem progress_mem {x s i k : ℕ} (lt : i < k) (up : x+s*i ≤ top) (xs : List ℕ) :
    x+s*i+7 ∈ progress s k x xs := by
  induction k generalizing x i xs with
  | zero => omega
  | succ k ih =>
    rw [progress,if_pos (Nat.ble_eq.mpr (by omega : x ≤ top))]
    cases i with
    | zero =>
      rw [mul_zero,add_zero]
      exact (progress_bounds s k (x+s) ((x+7)::xs)).1 (List.mem_cons_self ..)
    | succ i =>
      rw [show x+s*(i+1)=x+s+s*i by ring] at up ⊢
      exact ih (by omega) up ((x+7)::xs)

theorem one_bounds (P Q lim k : ℕ) (xs : List ℕ) :
    xs ⊆ addOne P Q lim k xs ∧ (Safe xs → Safe (addOne P Q lim k xs)) := by
  unfold addOne
  split
  · exact progress_bounds _ _ _ xs
  exact ⟨fun _ h => h,id⟩

theorem all_bounds (P Q lim a j : ℕ) (xs : List ℕ) :
    xs ⊆ addAll P Q lim a j xs ∧ (Safe xs → Safe (addAll P Q lim a j xs)) := by
  induction j generalizing xs with
  | zero => exact ⟨fun _ h => h,id⟩
  | succ j ih =>
    let r := a*(j+1)%Q
    let v := addOne P Q lim ((Q-r)%Q) xs
    have h := one_bounds P Q lim ((Q-r)%Q) xs
    have k := one_bounds P Q lim r v
    have t := ih (addOne P Q lim r v)
    exact ⟨fun _ e => t.1 (k.1 (h.1 e)),fun e => t.2 (k.2 (h.2 e))⟩

theorem one_mem {P Q k lim : ℕ} (lp : 3001^3 ≤ P) (lq : 3001^3 ≤ Q)
    (le : P*k ≤ top) (bound : k ≤ lim) (xs : List ℕ) :
    P*k+7 ∈ addOne P Q lim (k%Q) xs := by
  have pq : 0 < Q := by omega
  have lt : k/Q < 22 := by
    by_contra! bad
    have hk : 22*3001^3 ≤ k := (Nat.mul_le_mul_left 22 lq).trans
      ((Nat.le_div_iff_mul_le pq).mp bad)
    have h := Nat.mul_le_mul lp hk
    unfold top at *
    omega
  have eq : P*k=P*(k%Q)+P*Q*(k/Q) := by
    rw [mul_assoc,← mul_add,Nat.mod_add_div]
  unfold addOne
  rw [if_pos (Nat.ble_eq.mpr ((Nat.mod_le _ _).trans bound))]
  rw [eq] at le ⊢
  exact progress_mem lt le xs

theorem all_mem {P Q k lim a j t : ℕ} (lp : 3001^3 ≤ P) (lq : 3001^3 ≤ Q)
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

theorem enter {P Q k y lim a : ℕ} (inv : P*a%Q = 1) (lp : 3001^3 ≤ P)
    (lq : 3001^3 ≤ Q) (le : P*k ≤ top) (bound : k ≤ lim) (div : Q ∣ y)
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

end Near
