import FanSeries
import SkipMore

namespace Fan.Extended
open Cubic BatchCube

def last (v x : Nat) : Bool :=
  [0,1,2,3,4,5,6,7].all fun j => !v.testBit j || SkipD.extra (x-j)

def descend : Nat → Nat → Nat → Bool
  | 0, v, x => Nat.beq v 0 || last (Nat.mod v stride) (Nat.mod x stride)
  | n+1, v, x =>
    Nat.beq v 0 ||
      let s := Nat.pow stride (Nat.pow 2 n)
      descend n (Nat.mod v s) (Nat.mod x s) && descend n (Nat.div v s) (Nat.div x s)

def block (depth u x mask : Nat) (primes : List Nat) : Bool :=
  Nat.beq (existsSlot u x) 0 || descend depth (selected u x mask primes) x

def series (u D x m : ℕ) (rs : List ℕ) (off : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    block 11 u (Nat.add x (Nat.mul (Nat.mul (Nat.add off n) D) u)) m rs &&
    series u D x m rs off n

def check (ps rs : List ℕ) (bits : ℕ) (a : Plate) (off n : ℕ) : Bool :=
  let u := unitVec a.width
  let D := ps.prod^3
  let x := residues u D (combine D a.cols ps bits)
  series u D x a.marks rs off n

theorem last_ok {v x : ℕ} (h : last v x = true) : Fan.last v x = true := by
  rw [last,List.all_eq_true] at h
  rw [Fan.last,List.all_eq_true]
  intro i hi
  have k := h i hi
  simp only [Bool.or_eq_true] at k ⊢
  exact Or.imp_right SkipD.extra_ok k

theorem descend_ok {n v x : ℕ} (h : descend n v x = true) : Fan.descend n v x = true := by
  induction n generalizing v x with
  | zero =>
    rw [descend,Bool.or_eq_true] at h
    rw [Fan.descend,Bool.or_eq_true]
    exact Or.imp_right last_ok h
  | succ n ih =>
    rw [descend,Bool.or_eq_true] at h
    rw [Fan.descend,Bool.or_eq_true]
    apply Or.imp_right _ h
    dsimp only
    rw [Bool.and_eq_true,Bool.and_eq_true]
    exact fun a => ⟨ih a.1,ih a.2⟩

theorem block_ok {n u x m : ℕ} {rs : List ℕ} (h : block n u x m rs = true) :
    Fan.block n u x m rs = true := by
  rw [block,Bool.or_eq_true] at h
  rw [Fan.block,Bool.or_eq_true]
  exact Or.imp_right descend_ok h

theorem series_ok {u D x m off n : ℕ} {rs : List ℕ} (h : series u D x m rs off n = true) :
    Fan.series u D x m rs off n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series,Bool.and_eq_true] at h
    rw [Fan.series,Bool.and_eq_true]
    exact ⟨block_ok h.1,ih h.2⟩

theorem faster {ps rs : List ℕ} {bits off n : ℕ} {a : Plate}
    (h : check ps rs bits a off n = true) : sequence ps rs bits a off n :=
  series_ok h

theorem piece {ps rs : List ℕ} {a : Plate} (bits : ℕ)
    (up : ps.prod^3 ≤ 2^107) (v : verify (ps.prod^3) ps bits = true)
    (h : check ps rs bits a 0 (top/ps.prod^3+1) = true) : rangeSafe ps rs [a] :=
  finish_series up v (faster h)

end Fan.Extended
