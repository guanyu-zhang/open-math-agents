import FanRealize

namespace Fan
open Cubic BatchCube

def series (u D x m : ℕ) (rs : List ℕ) (off : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    block 11 u (Nat.add x (Nat.mul (Nat.mul (Nat.add off n) D) u)) m rs &&
    series u D x m rs off n

def sequence (ps rs : List ℕ) (bits : ℕ) (a : Plate) (off n : ℕ) :=
  let u := unitVec a.width
  let D := ps.prod^3
  let x := residues u D (combine D a.cols ps bits)
  series u D x a.marks rs off n = true

theorem addSeries {ps rs : List ℕ} {bits off n k : ℕ} {a : Plate}
    (ha : sequence ps rs bits a off n)
    (hb : sequence ps rs bits a (off+n) k) : sequence ps rs bits a off (n+k) := by
  unfold sequence at *
  dsimp only at *
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [series,Bool.and_eq_true] at hb
    rw [← Nat.add_assoc,series,Bool.and_eq_true]
    refine ⟨?_,ih hb.2⟩
    have e : Nat.add off (n+k) = Nat.add (off+n) k := (Nat.add_assoc ..).symm
    rw [e]
    exact hb.1

theorem series_group (u D x m : ℕ) (rs : List ℕ) (n : ℕ) :
    series u D x m rs 0 n = group u D x m rs 11 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series,group,ih,show Nat.add 0 n=n from Nat.zero_add _]

theorem finish_series {ps rs : List ℕ} {bits : ℕ} {a : Plate}
    (up : ps.prod^3 ≤ 2^107)
    (v : verify (ps.prod^3) ps bits = true)
    (h : sequence ps rs bits a 0 (top/ps.prod^3+1)) :
    rangeSafe ps rs [a] := by
  unfold sequence at h
  dsimp only at h
  rw [series_group] at h
  intro a' ha n z r t o f
  rw [List.mem_singleton] at ha
  subst a'
  apply run_ok o f up v
  rw [run]
  rw [Bool.or_eq_true]
  exact Or.inr h

end Fan
