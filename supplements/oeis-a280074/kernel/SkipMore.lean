import SkipNext3
import FastGcd

namespace SkipD
open Cubic

def longer (r : ℕ) := if Nat.ble (r+1) (4444323^3) then check r prod1 4444323
  else if Nat.ble (r+1) (6541475^3) then check r prod2 6541475
  else check r prod3 8638627

theorem longer_ok {r : ℕ} (h : longer r = true) : roughTest 25100000 r 250019 = true := by
  unfold longer at h
  split at h
  · exact ok holds_prod1 (by decide) h
  split at h
  · exact ok holds_prod2 (by decide) h
  exact ok holds_prod3 (by decide) h

def fourth (t : ℕ) : Bool :=
  let M := PowerFour.largeProduct
  let u := t / Nat.gcd t M
  let b := Nat.gcd u M
  let v := u / b
  let c := Nat.gcd v M
  let r := v / c
  c%b == 0 && longer r && Nat.gcd r M == 1 && nonSquare r

theorem fourth_ok {t : ℕ} (h : fourth t = true) :
    noTwo PowerFour.largeProduct 250018 25100000 t = true := by
  simp only [fourth,noTwo,Bool.and_eq_true] at *
  exact ⟨⟨⟨h.1.1.1,longer_ok h.1.1.2⟩,h.1.2⟩,h.2⟩

def extra (n : ℕ) := speed n ||
  [0,1,2,3,4,5,6,7].any (fun i => fourth (Nat.add n i))

theorem extra_ok {n : ℕ} (h : extra n = true) : reject n = true := by
  rw [extra,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with good|⟨i,m,p⟩
  · exact speed_ok good
  rw [reject,Bool.or_eq_true,List.any_eq_true]
  exact .inr ⟨i,m,fourth_ok p⟩

end SkipD
