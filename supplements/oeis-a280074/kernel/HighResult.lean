import HighMargins

namespace BigPair
open BatchCube Cubic

theorem aside_zero {i : ℕ} {js : List ℕ} (hi : i ∉ js) : digit (aside js) i = 0 := by
  induction js with
  | nil => simp [aside,digit]
  | cons j js ih =>
    rw [List.mem_cons,not_or] at hi
    have dig (x y : ℕ) : digit (x ||| y) i = digit x i ||| digit y i := by
      simp only [digit,stride,← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]
    have s : digit (radix^j) i = 0 := by
      change stride^j/stride^i%stride=0
      rcases lt_or_gt_of_ne hi.1 with l|l
      · rw [Nat.pow_div l.le (by decide : 0 < stride)]
        exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
      · have t : stride^j < stride^i := Nat.pow_lt_pow_right (by decide) l
        rw [Nat.div_eq_of_lt t,Nat.zero_mod]
    change digit (radix^j ||| aside js) i = _
    rw [dig,s,ih hi.2,Nat.zero_or]

theorem inverse_ok {P Q a t : ℕ} (pos : 1 < Q)
    (eq : P*a + (Q-1) = t*Q) : P*a%Q = 1 := by
  have m : Q ∣ P*a+(Q-1) := ⟨t,eq.trans (Nat.mul_comm t Q)⟩
  have rel : P*a+(Q-1) ≡ 1+(Q-1) [MOD Q] := by
    rw [show 1+(Q-1)=Q by omega]
    exact Eq.trans (Nat.mod_eq_zero_of_dvd m) (Nat.mod_self Q).symm
  exact Eq.trans (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (Q-1)) rel) (Nat.mod_eq_of_lt pos)

set_option maxHeartbeats 1000000 in
theorem valid_at {k h q i : ℕ} {f : ℕ → ℕ} {js : List ℕ}
    (checked : valid k h (vec k f) (q,js))
    (hf : ∀ j < k, f j < 2^21) (lo : 1 < q^3) (hi : q^3 < cut)
    (index : i < k) (outside : i ∉ js) {lim : ℕ} (hle : lim ≤ top/h^3) :
    ∃ a : ℕ, (f i)^3*a%q^3 = 1 ∧ interior (q^3) a lim := by
  obtain ⟨code,check⟩ := checked
  let Q := q^3
  let d := margin h Q
  let u := unitVec k
  let m := (cut-1)*u
  let va := code &&& m
  let mask := mark u va Q d
  let w := product u (vec k f) va + (Q-1)*u + mask
  change (Nat.ble (2*d+1) scale && Nat.beq mask (aside js) &&
    Nat.beq w (((w/Q) &&& m)*Q)) = true at check
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at check
  let g := fun j => digit code j % cut
  have cl : va = vec k g := clip code k
  have ha (j : ℕ) (hj : j < k) : g j < cut := Nat.mod_lt _ (by decide)
  let r := fun j => tag Q d (g j)
  have ht : mask = vec k r := by
    unfold mask u
    rw [cl]
    exact tag_vec ha check.1.1
  have hb : bounded k r := fun j _ => (tag_le Q d (g j)).trans_lt (by decide : 1 < stride)
  have good : r i = 0 := by
    rw [← vec_digit hb index,← ht,check.1.2]
    exact aside_zero outside
  let term := fun j => f j ^ 3 * g j + (Q-1) + r j
  have we : w = vec k term := by
    unfold w u
    rw [ht,cl,triple hf ha,broadcast,vec_add,vec_add]
  have wc : bounded k term := by
    intro j hj
    have e1 := Nat.mul_le_mul (Nat.pow_le_pow_left (hf j hj).le 3) (ha j hj).le
    have e2 : r j ≤ 1 := tag_le Q d (g j)
    change f j ^ 3 * g j + (Q-1) + r j < stride
    change Q < cut at hi
    unfold cut stride at *
    omega
  let b := fun j => digit (w/Q) j % cut
  have bc : bounded k (fun j => b j * Q) := by
    intro j _
    have l : b j ≤ cut := (Nat.mod_lt _ (by decide : 0 < cut)).le
    exact (Nat.mul_le_mul l hi.le).trans_lt (by decide : cut*cut < stride)
  have rc : w = vec k (fun j => b j * Q) := by
    have cl' : w/Q &&& m = vec k b := clip _ _
    exact check.2.trans (by rw [cl',vec_mul])
  have same := congrArg (fun x => digit x i) (we.symm.trans rc)
  change digit (vec k term) i = digit (vec k (fun j => b j*Q)) i at same
  rw [vec_digit wc index,vec_digit bc index] at same
  unfold term at same
  rw [good,add_zero] at same
  exact ⟨g i,inverse_ok lo same,tag_ok (ha _ index) hi (by omega) hle good⟩

end BigPair
