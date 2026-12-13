import SkipRanges

namespace SkipD
open Cubic

def base := wideValue 8 1
theorem hbase : holds base 1 4097 := build (k:=8) (by decide +kernel)

/-- If d divides r in this interval, it divides g. A proper cofactor
of d in g would be between 2 and 4096, which the small gcd excludes. -/
def check (r G upper : ℕ) : Bool :=
  Nat.ble (r+1) (upper^3) &&
    let g := Nat.gcd r G
    Nat.beq g 1 || (Nat.ble (g+1) (4097*250019) && Nat.beq (Nat.gcd g base) 1 && test r g)

theorem ok {r G upper : ℕ} (tab : holds G 250019 upper)
    (lim : upper ≤ 250019 + 25100000) (h : check r G upper = true) :
    roughTest 25100000 r 250019 = true := by
  unfold check at h
  dsimp only at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  have top' : r < upper^3 := h.1
  refine back (top'.trans_le (Nat.pow_le_pow_left lim _)) ?_
  intro v l u
  have lt : v < upper := by
    by_contra! e
    have a := Nat.mul_le_mul (Nat.mul_le_mul e e) e
    rw [pow_succ,pow_two] at top'
    omega
  let g := Nat.gcd r G
  by_cases dv : v ∣ r
  · have d : v ∣ g := Nat.dvd_gcd dv (tab _ l lt)
    rcases h.2 with one|⟨⟨le,co⟩,pass⟩
    · have := Nat.eq_one_of_dvd_one (show v ∣ 1 from one ▸ d)
      omega
    change g+1 ≤ _ at le
    change g.gcd base=1 at co
    change test r g=true at pass
    obtain ⟨t,et⟩ := d
    have tpos : 1 ≤ t := by
      by_contra! e
      have gz : g=0 := by rw [et,show t=0 by omega,mul_zero]
      have bz : base=1 := by simpa [gz] using co
      have a := hbase 2 (by decide) (by decide)
      rw [bz] at a
      exact (by decide : ¬2 ∣ 1) a
    have lt' : t < 4097 := by
      by_contra! e
      have := Nat.mul_le_mul l e
      omega
    have a := Nat.dvd_gcd (show t ∣ g from et.symm ▸ dvd_mul_left _ _) (hbase t tpos lt')
    rw [co] at a
    rw [et,Nat.eq_one_of_dvd_one a,mul_one] at pass
    exact pass
  simp [test,← Nat.dvd_iff_mod_eq_zero,dv]

def quick (r : ℕ) := if Nat.ble (r+1) (512163^3) then check r r0 512163
  else check r prod 2347171

theorem quick_ok {r : ℕ} (h : quick r = true) : roughTest 25100000 r 250019 = true := by
  unfold quick at h
  split at h
  · exact ok h0 (by decide) h
  exact ok holds_prod (by decide) h

def third (t : ℕ) : Bool :=
  let M := PowerFour.largeProduct
  let u := t / Nat.gcd t M
  let b := Nat.gcd u M
  let v := u / b
  let c := Nat.gcd v M
  let r := v / c
  c%b == 0 && quick r && Nat.gcd r M == 1 && nonSquare r

theorem third_ok {t : ℕ} (h : third t = true) :
    noTwo PowerFour.largeProduct 250018 25100000 t = true := by
  simp only [third,noTwo,Bool.and_eq_true] at *
  exact ⟨⟨⟨h.1.1.1,quick_ok h.1.1.2⟩,h.1.2⟩,h.2⟩

def skip (n : ℕ) : Bool :=
  [0,1,2,3,4,5,6,7].any (fun i => noTwo PowerFour.smallProduct 40000 0 (n+i)) ||
  [0,1,2,3,4,5,6,7].any (fun i => noTwo PowerFour.largeProduct 250018 0 (n+i)) ||
  [0,1,2,3,4,5,6,7].any (fun i => third (n+i))

theorem skip_ok {n : ℕ} (h : skip n = true) : reject n = true := by
  rw [skip,Bool.or_eq_true] at h
  rw [reject,Bool.or_eq_true]
  apply Or.imp_right _ h
  simp only [List.any_eq_true]
  rintro ⟨i,hi,hit⟩
  exact ⟨i,hi,third_ok hit⟩

end SkipD
