import FastRoot

namespace SkipD
open Cubic

theorem fold_gcd {x y m : ℕ} (h : y ∣ x) :
    Nat.gcd y (Nat.gcd x m) = Nat.gcd y m :=
  Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h)
      (Nat.gcd_dvd_right _ _)))

def simple (M cutoff t : ℕ) : Bool :=
  let a := Nat.gcd t M
  let u := Nat.div t a
  let b := Nat.gcd u a
  let v := Nat.div u b
  let r := Nat.div v b
  Nat.beq (Nat.mod v b) 0 && Nat.ble (Nat.add r 1) cutoff &&
    Nat.beq (Nat.gcd r b) 1 && swift r

theorem eq_divisor {b v u M : ℕ} (bv : b ∣ v) (bm : b ∣ M) (vu : v ∣ u)
    (e : b = Nat.gcd u M) : Nat.gcd v M = b :=
  Nat.dvd_antisymm
    (e.symm ▸ Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans vu) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd bv bm)

theorem simple_ok {M cutoff t : ℕ} (h : simple M ((cutoff+1)*(cutoff+1)*(cutoff+1)) t = true) :
    noTwo M cutoff 0 t = true := by
  let a := Nat.gcd t M
  let u := t/a
  let b := Nat.gcd u M
  let v := u/b
  let r := v/b
  have au : u ∣ t := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have eq : Nat.gcd u a = b := fold_gcd au
  let K := (cutoff+1)*(cutoff+1)*(cutoff+1)
  change (Nat.beq (u / (Nat.gcd u a) % Nat.gcd u a) 0 &&
    Nat.ble (u / (Nat.gcd u a) / Nat.gcd u a + 1) K &&
    Nat.beq (Nat.gcd (u / Nat.gcd u a / Nat.gcd u a) (Nat.gcd u a)) 1 &&
    swift (u / Nat.gcd u a / Nat.gcd u a)) = true at h
  rw [eq] at h
  simp only [Bool.and_eq_true,Nat.beq_eq,← Nat.dvd_iff_mod_eq_zero] at h
  have vu : v ∣ u := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have bv : b ∣ v := h.1.1.1
  have gc : Nat.gcd v M = b := eq_divisor bv (Nat.gcd_dvd_right _ _) vu rfl
  have rv : r ∣ u := (Nat.div_dvd_of_dvd bv).trans vu
  have gr : Nat.gcd r b = Nat.gcd r M := fold_gcd rv
  change (Nat.gcd v M % b == 0 && roughTest 0 (v / Nat.gcd v M) (cutoff+1) &&
    Nat.gcd (v / Nat.gcd v M) M == 1 && nonSquare (v / Nat.gcd v M)) = true
  rw [gc,roughTest,← gr]
  simp only [Bool.and_eq_true,beq_iff_eq,Nat.mod_self]
  exact ⟨⟨⟨True.intro,h.1.1.2⟩,h.1.2⟩,swift_ok h.2⟩

def speed (n : ℕ) : Bool :=
  [0,1,2,3,4,5,6,7].any (fun i => simple PowerFour.smallProduct (40001^3) (Nat.add n i)) ||
  [0,1,2,3,4,5,6,7].any (fun i => simple PowerFour.largeProduct (250019^3) (Nat.add n i)) ||
  [0,1,2,3,4,5,6,7].any (fun i => third (Nat.add n i))

theorem speed_ok {n : ℕ} (h : speed n = true) : reject n = true := by
  simp only [speed,reject,Bool.or_eq_true,List.any_eq_true] at *
  rcases h with (⟨i,m,p⟩|⟨i,m,p⟩)|⟨i,m,p⟩
  · exact .inl (.inl ⟨i,m,simple_ok p⟩)
  · exact .inl (.inr ⟨i,m,simple_ok p⟩)
  exact .inr ⟨i,m,third_ok p⟩

end SkipD
