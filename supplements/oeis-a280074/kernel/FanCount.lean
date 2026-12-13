import FanRange

namespace Fan.Count
open Cubic BatchCube

theorem lower {x : ℕ} {ps bs : List ℕ} (sub : bs.Sublist ps) (small : x < err)
    (h : ∀ q ∈ bs, 3 ≤ q ∧ x%q^3 ≤ 14) :
    bs.length*b ≤ score x ps := by
  induction sub with
  | slnil => simp
  | @cons bs ps q sub ih =>
    change bs.length*b ≤ BatchCube.weight q x + score x ps
    exact (ih h).trans (Nat.le_add_left _ _)
  | @cons_cons bs ps q sub ih =>
    have wt := h q (List.mem_cons_self ..)
    have eq := weight_hit small wt.1 (by
      rw [← show q^3=q*q*q by ring]
      exact wt.2)
    change (bs.length+1)*b ≤ BatchCube.weight q x + score x ps
    rw [eq,add_mul,one_mul,add_comm b]
    exact Nat.add_le_add (ih (fun p hp => h p (List.mem_cons_of_mem _ hp))) le_rfl

theorem four {n z r : ℕ} {y : ℕ → ℕ} {ps bs rs : List ℕ}
    (a : Trace n z y (ps++bs)) (d : ps.length=3)
    (bounds : boundedRest rs) (sub : bs.Sublist rs) (l : n ≤ r) (u : r ≤ n+7) :
    4*b ≤ score (r+7) rs := by
  have len := a.len
  rw [List.length_append,d] at len
  have hv : r+7 < err := (Nat.add_le_add_right (u.trans a.cap) 7).trans_lt
    (by decide : top+7 < err)
  rw [show 4=bs.length by omega]
  apply lower sub hv
  intro q hq
  have m : q ∈ ps++bs := List.mem_append.mpr (Or.inr hq)
  have lo := a.lo _ m
  have hi := a.up _ m
  have bq := (bounds _ (sub.subset hq)).1
  have size : 27 ≤ q^3 := Nat.pow_le_pow_left bq 3
  refine ⟨bq,?_⟩
  calc
    _ = (r+7-y q + y q)%q^3 := by rw [Nat.sub_add_cancel (by omega : y q ≤ r+7)]
    _ = r+7-y q := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (a.cube _ m),add_zero,Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : r+7-y q < q^3)]
    _ ≤ _ := by omega

def votes (u x : ℕ) (ps : List ℕ) :=
  let y := Nat.land (Nat.add x (Nat.mul 7 u)) (Nat.mul (Nat.sub (2^76) 1) u)
  Nat.land (Nat.add (Nat.mul (Nat.mul 508 b) u) (total u y ps)) (Nat.mul (existsSlot u x) 64)

theorem active {k i : ℕ} {f : ℕ → ℕ} {ps : List ℕ} (hi : i < k)
    (hv : ∀ j < k, f j ≤ C+top) (ok : f i ≤ top)
    (low : ∀ q ∈ ps, 3 ≤ q) (len : ps.length ≤ 512)
    (fourth : 4*b ≤ score (f i+7) ps) :
    votes (unitVec k) (vec k f) ps ≠ 0 := by
  let g j := (f j+7)%2^76
  have h : ∀ j < k, g j < err := fun j _ => (Nat.mod_lt _ (Nat.two_pow_pos 76)).trans
    (by decide : 2^76 < err)
  have eq : g i=f i+7 := Nat.mod_eq_of_lt ((Nat.add_le_add_right ok 7).trans_lt
    (by decide : top+7 < 2^76))
  rw [← eq] at fourth
  have bound (y : ℕ) : score y ps ≤ 512*b :=
    (score_bound y ps).trans (Nat.mul_le_mul_right _ len)
  have bd : bounded k (fun j => 508*b+score (g j) ps) := by
    intro j _
    have hb := bound (g j)
    change 508*b+score (g j) ps < stride
    unfold b stride at *
    omega
  let w j := (C+top-f j) &&& C
  have bw : bounded k (fun j => w j*64) := fun j _ =>
    (Nat.mul_le_mul_right 64 (show w j ≤ C from Nat.and_le_right)).trans_lt
      (by decide : C*64 < stride)
  have wi : w i = C := highBit (i:=115) (by change C ≤ _; omega)
    ((Nat.sub_le _ _).trans_lt (by decide : C+top < 2^(115+1)))
  have key : digit (votes (unitVec k) (vec k f) ps) i ≠ 0 := by
    change digit ((508*b*unitVec k + total (unitVec k)
      ((vec k f + 7*unitVec k) &&& ((2^76-1)*unitVec k)) ps) &&&
      (Dual.live (unitVec k) (vec k f)*64)) i ≠ 0
    rw [Dual.clip76 hv,total_eq h low,broadcast,vec_add,Dual.live_vec hv,vec_mul]
    change digit ((vec k fun j => 508 * b + score (g j) ps) &&& vec k fun j => w j * 64) i ≠ 0
    rw [vec_and bd bw]
    rw [vec_digit (fun j hj => Nat.and_le_right.trans_lt (bw j hj)) hi]
    have hb := bound (g i)
    have lo : 2^121 ≤ 508*b+score (g i) ps := by unfold b at *; omega
    have up : 508*b+score (g i) ps < 2^(121+1) := by unfold b at *; omega
    change 508*b+score (g i) ps &&& (w i*64) ≠ 0
    rw [wi,show C*64=2^121 by decide,highBit lo up]
    decide
  exact fun e => key (by simp [e,digit])

end Fan.Count
