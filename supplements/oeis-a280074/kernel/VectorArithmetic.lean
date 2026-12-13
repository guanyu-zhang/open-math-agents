import VectorDigits

namespace BatchCube

def weight (q y : ℕ) : ℕ :=
  let a := b / q^3
  (b + err + 14*a - (y*a + err)%b) &&& b

theorem weight_le (q y : ℕ) : weight q y ≤ b := Nat.and_le_right

theorem bound_a {q : ℕ} (lo : 3 ≤ q) : b / q^3 ≤ b/27 := by
  have h : 27 ≤ q^3 := Nat.pow_le_pow_left lo 3
  exact Nat.div_le_div_left h (by decide)

theorem highBit {x i : ℕ} (lo : 2^i ≤ x) (hi : x < 2^(i+1)) : x &&& 2^i = 2^i := by
  have h := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt lo hi
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases he : i=j
  · subst j
    simp [Nat.testBit_and,h]
  simp [Nat.testBit_and,he]

/-- The quotient truncation changes the residue, after scaling, by
at most y. The added err moves the whole interval above zero. -/
theorem small_remainder {d y : ℕ} (hy : y < err) (pos : 0 < d) (h : y % d ≤ 14) :
    (y*(b/d)+err)%b ≤ err + 14*(b/d) := by
  let t := y/d
  let a := b/d
  let r := b%d
  have h1 : t*r ≤ y := by
    have hl : t*d ≤ y := Nat.div_mul_le_self _ _
    exact (Nat.mul_le_mul_left _ (Nat.mod_lt _ pos).le).trans hl
  have eq : y*a + err = b*t + ((err-t*r) + (y%d)*a) := by
    have h2 : r + d*a = b := Nat.mod_add_div _ _
    have h3 : y%d + d*t = y := Nat.mod_add_div _ _
    calc
      _ = (y%d + d*t)*a + ((err-t*r) + t*r) := by rw [h3, Nat.sub_add_cancel (by omega)]
      _ = (r+d*a)*t + ((err-t*r) + (y%d)*a) := by ring
      _ = _ := by rw [h2]
  change (y*a+err)%b ≤ err+14*a
  rw [eq,add_comm (b*t),Nat.add_mul_mod_self_left]
  exact (Nat.mod_le _ _).trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_right _ h))

theorem weight_hit {q y : ℕ} (hy : y < err) (lo : 3 ≤ q)
    (h : y % (q*q*q) ≤ 14) : weight q y = b := by
  rw [show q*q*q = q^3 by ring] at h
  have hs := small_remainder hy (by positivity : 0 < q^3) h
  have ha := bound_a lo
  apply highBit (i:=112)
  · unfold b err at *
    omega
  · unfold b err at *
    omega

theorem mark_eq {q k : ℕ} {f : ℕ → ℕ} (lo : 3 ≤ q) (h : ∀ i < k, f i < err) :
    mark (unitVec k) (vec k f) q = vec k (fun i => weight q (f i)) := by
  let a := b/q^3
  have ha : a ≤ b/27 := bound_a lo
  have hv : bounded k (fun i => f i*a+err) := by
    intro i hi
    have h1 := Nat.mul_le_mul (h i hi).le ha
    change f i*a+err < stride
    unfold b err stride at *
    omega
  have hw : bounded k (fun _ => b-1) := fun _ _ => by change b-1 < stride; decide
  have hb : bounded k (fun _ => b) := fun _ _ => by change b < stride; decide
  change ((b+err+14*a)*unitVec k -
    ((vec k f*a + err*unitVec k) &&& ((b-1)*unitVec k))) &&& (b*unitVec k) = _
  rw [broadcast,broadcast,broadcast,broadcast,vec_mul,vec_add,vec_and hv hw]
  have hm : ∀ i < k, (f i*a + err) &&& (b-1) ≤ b+err+14*a :=
    fun i _ => Nat.and_le_right.trans (by omega)
  have bd : bounded k (fun i => b+err+14*a-((f i*a+err) &&& (b-1))) := by
    intro i _
    apply lt_of_le_of_lt (Nat.sub_le _ _)
    unfold b err stride at *
    omega
  rw [vec_sub hm,vec_and bd hb]
  apply vec_ext
  intro i _
  simp only [weight,show (f i*a+err) &&& (b-1) = (f i*a+err)%b from
    Nat.and_two_pow_sub_one_eq_mod _ 112]
  rfl

def score (y : ℕ) (ps : List ℕ) := (ps.map (fun q => weight q y)).sum

theorem total_eq {k : ℕ} {f : ℕ → ℕ} (h : ∀ i < k, f i < err)
    {ps : List ℕ} (low : ∀ q ∈ ps, 3 ≤ q) :
    total (unitVec k) (vec k f) ps = vec k (fun i => score (f i) ps) := by
  induction ps with
  | nil => simp [total,score,vec_zero]
  | cons q ps ih =>
    have a := mark_eq (low q (by simp)) h
    have b' := ih (fun t ht => low _ (List.mem_cons_of_mem _ ht))
    change mark _ _ q + total _ _ ps = _
    rw [a,b',vec_add]
    simp [score]

theorem score_bound (y : ℕ) (ps : List ℕ) : score y ps ≤ ps.length*b := by
  induction ps with
  | nil => simp [score]
  | cons q ps ih =>
    change weight q y + score y ps ≤ (ps.length+1)*b
    rw [add_mul,one_mul,add_comm (weight q y)]
    exact Nat.add_le_add ih (weight_le _ _)

theorem flag_hit {i k : ℕ} {f : ℕ → ℕ} (hi : i < k) (h : ∀ t < k, f t < err)
    {ps : List ℕ} (low : ∀ q ∈ ps, 3 ≤ q) (len : ps.length ≤ 512)
    (enough : 5*b ≤ score (f i) ps) :
    digit (flags (unitVec k) (vec k f) ps) i ≠ 0 := by
  have bound (y : ℕ) : score y ps ≤ 512*b :=
    (score_bound y ps).trans (Nat.mul_le_mul_right _ len)
  have bd : bounded k (fun j => 507*b+score (f j) ps) := by
    intro j _
    have hb := bound (f j)
    change 507*b+score (f j) ps < stride
    unfold b stride at *
    omega
  have hm : bounded k (fun _ => 512*b) := fun _ _ => by change 512*b < stride; decide
  change digit ((507*b*unitVec k+total (unitVec k) (vec k f) ps) &&& (512*b*unitVec k)) i ≠ 0
  rw [total_eq h low,broadcast,broadcast,vec_add,vec_and bd hm]
  rw [vec_digit (fun _ _ => Nat.and_le_right.trans_lt (by decide : 512*b < stride)) hi]
  have hb := bound (f i)
  have lo : 2^121 ≤ 507*b+score (f i) ps := by unfold b at *; omega
  have up : 507*b+score (f i) ps < 2^(121+1) := by unfold b at *; omega
  rw [show 512*b=2^121 by decide,highBit lo up]
  decide

end BatchCube
