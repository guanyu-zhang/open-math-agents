import FourLogic
import DenseFour

namespace PowerFour.Dense

theorem nextIndex {p i y s k : ℕ} (hp : 1 < p^4)
    (ha : s*inverse p s%p^4 = 1)
    (h : p^4 ∣ y+s*k+i) :
    k%p^4 = ((p^4-(y+i)%p^4)*inverse p s)%p^4 := by
  apply recover hp ha
  apply (Nat.mod_modEq (y+i) (p^4)).symm.add_left_cancel
  rw [Nat.add_sub_of_le (Nat.mod_lt _ (by omega : 0 < p^4)).le]
  rw [show y+i+s*k = y+s*k+i by omega]
  exact (Nat.modEq_zero_iff_dvd.mpr h).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm

theorem sound {t n y s k : ℕ} {js ps : List ℕ} {f : ℕ → ℕ}
    (hu : n ≤ top) (hfinal : possible smallProduct (n+t) = true)
    (cs : walk t js ps y s = true) (hn : n=y+s*k)
    (nodup : js.Nodup)
    (hf : ∀ j ∈ js, f j ∈ ps ∧ 1 < (f j)^4 ∧ (f j)^4 ∣ n+j)
    (hi : ∀ j ∈ js, ∀ i ∈ js, f j = f i → j = i) : False := by
  induction js generalizing ps y s k with
  | nil =>
    change (Nat.ble (top+1) s && !(Nat.ble y top && possible smallProduct (y+t))) = true at cs
    rw [Bool.and_eq_true,Nat.ble_eq] at cs
    have he : k = 0 := by
      by_contra! h
      have : s ≤ s*k := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [he,Nat.mul_zero,Nat.add_zero] at hn
    subst y
    have bad := cs.2
    rw [Nat.ble_eq.mpr hu,hfinal] at bad
    contradiction
  | cons i is ih =>
    obtain ⟨mem,hp,div⟩ := hf i (by simp)
    rw [walk, List.all_eq_true] at cs
    have hh := cs (f i) mem
    change (Nat.beq (s*inverse (f i) s%(f i)^4) 1 &&
      walk t is (ps.erase (f i))
        (y+s*((((f i)^4-(y+i)%(f i)^4)*inverse (f i) s)%(f i)^4)) (s*(f i)^4)) = true at hh
    rw [Bool.and_eq_true,Nat.beq_eq] at hh
    rw [hn] at div
    have hstep := nextIndex hp hh.1 div
    have eq : n = y+s*(k%(f i)^4)+s*(f i)^4*(k/(f i)^4) := by
      calc
        n = y+s*(k%(f i)^4+(f i)^4*(k/(f i)^4)) := by rw [Nat.mod_add_div,hn]
        _ = _ := by ring
    rw [hstep] at eq
    refine ih hh.2 eq (List.nodup_cons.mp nodup).2 ?_ ?_
    · intro j hj
      have jm := List.mem_cons_of_mem i hj
      obtain ⟨h,v,w⟩ := hf _ jm
      have ne : f j ≠ f i := by
        intro he
        have hji := hi _ jm _ (by simp) he
        exact (List.nodup_cons.mp nodup).1 (hji ▸ hj)
      exact ⟨(List.mem_erase_of_ne ne).mpr h,v,w⟩
    · intro j hj l hl
      exact hi _ (List.mem_cons_of_mem i hj) _ (List.mem_cons_of_mem i hl)

theorem start {t : ℕ} (h : tiny.all (initial t) = true) :
    walk t (positions.erase t) tiny 0 1 = true := by
  cases hg : positions.erase t with
  | nil =>
    have hh := List.all_eq_true.mp h 2 (by decide : 2 ∈ tiny)
    simp [initial,hg] at hh
  | cons i is =>
    rw [walk,List.all_eq_true]
    intro p hp
    have hh := List.all_eq_true.mp h p hp
    simp only [initial,hg,zero_add,one_mul] at hh
    change (Nat.beq (1*inverse p 1%p^4) 1 &&
      walk t is (tiny.erase p) (0+1*(((p^4-(0+i)%p^4)*inverse p 1)%p^4)) (1*p^4)) = true
    simpa only [zero_add,one_mul] using hh

theorem forceSecond {t n : ℕ} {f : ℕ → ℕ} (checks : tiny.all (initial t) = true)
    (hu : n ≤ top) (hfinal : possible smallProduct (n+t) = true)
    (hf : ∀ j < 8, (f j).Prime) (hd : ∀ j < 8, (f j)^4 ∣ n+j)
    (hi : ∀ j < 8, ∀ i < 8, f j = f i → j = i) :
    ∃ j < 8, j ≠ t ∧ 19 < f j := by
  by_contra! hm
  have nodup : positions.Nodup := by decide
  have small : ∀ a < 20, Nat.Prime a → a ∈ tiny := by decide +kernel
  have h8 (a : ℕ) (ha : a ∈ positions.erase t) : a < 8 := by
    have h := List.mem_of_mem_erase ha
    simp [positions] at h
    omega
  apply sound (f:=f) (k:=n) hu hfinal (start checks) (by simp) (nodup.erase t)
  · intro j hj
    have v := h8 _ hj
    have h := hm j v ((nodup.mem_erase_iff.mp hj).1)
    exact ⟨small _ (by omega) (hf _ v),
      lt_of_lt_of_le (by decide : 1 < 2^4) (Nat.pow_le_pow_left (hf _ v).two_le 4),hd _ v⟩
  · intro j hj a ha
    exact hi _ (h8 _ hj) _ (h8 _ ha)

end PowerFour.Dense
