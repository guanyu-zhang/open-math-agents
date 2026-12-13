import SkipFast
import Mathlib.Data.Nat.Sqrt

namespace SkipD
open Cubic

/-- An integer Newton step never goes below k and at least halves
the excess. The initial error is much less than 2^48. -/
theorem step_exact {a k r n : ℕ} (l : k*k ≤ r) (u : r < (k+1)*(k+1))
    (le : k ≤ a) (gap : a < k+2^n) : rootStep n r a = k := by
  induction n generalizing a with
  | zero =>
    rw [rootStep]
    rw [pow_zero] at gap
    omega
  | succ n ih =>
    rw [rootStep]
    by_cases e : k=a
    · subst a
      have d : k ≤ r/k := by
        by_cases z : k=0
        · simp [z]
        exact (Nat.le_div_iff_mul_le (by omega : 0<k)).mpr l
      exact if_pos (by omega)
    have p : 0 < a := by omega
    have x : r/a ≤ k := by
      have := (Nat.div_lt_iff_lt_mul p).mpr
        (u.trans_le (Nat.mul_le_mul_left _ (by omega : k+1≤a)))
      omega
    have y : k+k ≤ a+r/a := by
      by_contra! h
      have f : (r/a+1)*a ≤ (k+k-a)*a := Nat.mul_le_mul_right _ (by omega)
      have g := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (r/a))
      have i : a + (k+k-a) = k+k := Nat.add_sub_of_le ((Nat.le_add_right a (r/a)).trans h.le)
      have j := congrArg (fun z => z*a) i
      rw [add_mul,add_mul] at j
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le le
      have z : k*a+k*a ≤ a*a+k*k := by rw [ht]; nlinarith
      rw [← j] at z
      exact (Nat.le_of_add_le_add_left z).not_gt ((l.trans_lt g).trans_le f)
    rw [if_neg (by omega)]
    apply ih (by omega)
    rw [pow_succ] at gap
    omega

def mask_ok (d m : ℕ) := (List.range d).all fun x =>
  !(Nat.beq (Nat.land m (Nat.pow 2 (Nat.mod (Nat.mul x x) d))) 0)

def notHit (d m r : ℕ) := Nat.beq (Nat.land m (Nat.pow 2 (r % d))) 0

theorem no_hit {d m r : ℕ} (pos : 0 < d) (ok : mask_ok d m = true)
    (h : notHit d m r = true) (k : ℕ) : r ≠ k*k := by
  intro e
  obtain a := List.all_eq_true.mp ok (k%d) (List.mem_range.mpr (Nat.mod_lt k pos))
  change (!notHit d m (k%d*(k%d)))=true at a
  unfold notHit at *
  rw [e,Nat.mul_mod] at h
  simp only [h,Bool.not_true,Bool.false_eq_true] at a

theorem non {r : ℕ} (b : r < 2^76) (h : ∀ k, r ≠ k*k) : nonSquare r = true := by
  let k := r.sqrt
  have l : k*k ≤ r := Nat.sqrt_le _
  have u : r < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have le : k ≤ 2^38 := by
    by_contra! e
    have := Nat.mul_le_mul e.le e.le
    norm_num at this b
    omega
  have g := step_exact l u le (by omega : 2^38 < k+2^48)
  unfold nonSquare
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,g]
  exact Or.inr ⟨lt_of_le_of_ne l (h _).symm,u⟩

def b5040 : ℕ := 0x10000000002000010000000000000000002010010000000000200000002010002000000000000000000010000000002000012000200000010000002010000000000000000000000010002001000000003000000000000000002000002000002000011000000010000000000010002000000000210000000000002000200000000001000000002000002000010000000000010001000010002000002000010000000000002000000010201000000000010000002000000000002000210000000010002000002010012000000000000000000010000000202000010000000000000000002010010000200000000001002010003000000000000000200010000001002000012000000000010000002010000000000000200000000010002000000000002000000000200000002000002000202000010000000010000000000010002000000000010001000000003000000000000000200000002000002000011000000000010000000010002000002000211000000000002000000010000000000000010000002000000000002000010001000010002000002010012000000000000000000010001000002000010000200000000000002010210000000000000000002010002000000000001000000010000000002000012000000000010000002010000000200000000001000010002000000000002000200000000001002000002000002000010000000010000001000010202000000000010000000000002000000000201000000000002000002000010000000000210000000010002000002000010001000000002000000010000000200000010000002000001000002000010000200010002001002010213
set_option maxRecDepth 90000 in
set_option maxHeartbeats 200000000 in
theorem checks5040 : mask_ok 5040 b5040 = true := by decide +kernel

def b2431 : ℕ := 0x440021010190028040102040006c10208004000082120100c804a020600001182a00400000810440024080004068011400b0040640022103008808813402801100080600090400200200018001046020012100100c41420b0000800820003000d000010008801d02242200910808444060182014008c004002050004010200008400c83141080c080200260210d00240006000001064001008104400a01501800080404232012008048014400a0110000360011000802004009a084040010003900080c0102002004808820412000182000100a8058020420011101804480401a304500ac040100048000c0020000c400a030600800880a422001108180600440020800680014001044068012010308c00402301000108208074029010000020001900002202500a2045006010213
set_option maxRecDepth 90000 in
set_option maxHeartbeats 200000000 in
theorem checks2431 : mask_ok 2431 b2431 = true := by decide +kernel

def swift (r : ℕ) : Bool :=
  (Nat.ble (Nat.add r 1) (2^76) && (notHit 5040 b5040 r || notHit 2431 b2431 r)) || nonSquare r

theorem swift_ok {r : ℕ} (h : swift r = true) : nonSquare r = true := by
  rw [swift,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true] at h
  rcases h with ⟨b,a|a⟩|e
  · exact non b (no_hit (by decide) checks5040 a)
  · exact non b (no_hit (by decide) checks2431 a)
  exact e

end SkipD
