import LargeFour
import FourExclude
import CubeTransfer

namespace PowerFour

theorem good_of_prime {p : ℕ} (hp : p.Prime) (lo : 17 ≤ p)
    (hi : p ≤ 250018) : good p = true := by
  rcases List.mem_append.mp (inBases hp lo hi) with h|h <;> exact (List.mem_filter.mp h).2

theorem eligible_of_square {m d : ℕ} (hl : 12 ≤ m) (hu : m ≤ 6105) (h8 : ¬ 8 ∣ m)
    (hd : d.Prime) (h : d^2 ∣ m) : eligible m = true := by
  have hb : d < 79 := by
    by_contra! he
    have v : 79^2 ≤ m := le_trans (Nat.pow_le_pow_left he 2) (Nat.le_of_dvd (by omega) h)
    omega
  have ht : ∀ v < 79, Nat.Prime v → v ∣ carrier ∧ ¬ v*v ∣ carrier := by decide +kernel
  have hm := ht _ hb hd
  have dvd := Nat.dvd_gcd h (pow_dvd_pow_of_dvd hm.1 2)
  change (Nat.ble 12 m && !(Nat.beq (m%8) 0) &&
    !(Nat.beq (carrier % Nat.gcd m (carrier^2)) 0)) = true
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, ← Bool.not_eq_true,
    ← Nat.dvd_iff_mod_eq_zero]
  refine ⟨⟨hl,h8⟩,?_⟩
  intro hc
  exact hm.2 (by rw [← pow_two]; exact dvd.trans hc)

theorem excludeInterval {a b p m d : ℕ}
    (cert : interval a b = true) (la : 40001 ≤ a) (lp : a ≤ p) (up : p < b)
    (hp : p.Prime) (ub : p ≤ 127042)
    (lm : 12 ≤ m) (h8 : ¬8 ∣ m) (hd : d.Prime) (div : d^2 ∣ m)
    (hy : p^4*m ≤ top) (hz : 16 ≤ (p^4*m+7)%32) (hn : nearby largeProduct (p^4*m) = true) :
    False := by
  have ha : 0 < a^4 := pow_pos (by omega) _
  have hm : m ≤ top / a^4 := by
    rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lp _)) hy
  have hu : m ≤ 6105 := by
    have : 40001^4*m ≤ top :=
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (la.trans lp) _)) hy
    unfold top at this
    omega
  have hg := good_of_prime hp (by omega) (by omega)
  have el := eligible_of_square lm hu h8 hd div
  unfold interval at cert
  have h := List.all_eq_true.mp cert p
    (List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-a,by omega,by omega⟩,hg⟩)
  have h' := List.all_eq_true.mp h m
    (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hm),el⟩)
  change (!(Nat.ble 16 ((p^4*m+7)%32) && Nat.ble (p^4*m) top && nearby largeProduct (p^4*m))) = true at h'
  rw [Nat.ble_eq.mpr hz,Nat.ble_eq.mpr hy,hn] at h'
  contradiction

/-- Any hypothetical earlier fourth-power run admits a choice of bases
in the low table. At the unique multiple of eight choose the prime two. -/
theorem bounded (checks : ∀ p : ℕ, 40001 ≤ p → p < 127043 →
      ∃ a b : ℕ, 40001 ≤ a ∧ a ≤ p ∧ p < b ∧ interval a b = true)
    {n z : ℕ} (hn : 1 ≤ n) (hx : n ≤ 15629706728408103441368)
    (lo : n ≤ z) (up : z ≤ n+7) (hz : 8 ∣ z) (eq : z.factorization 2 = 4)
    (hs : ∀ i < 8, OMA.S_oeis_a280074.sig (n+i) = OMA.S_oeis_a280074.sig n) :
    ∀ i < 8, ∃ p : ℕ, p.Prime ∧ p ≤ 40000 ∧ p^4 ∣ n+i := by
  have h16 : 16 ∣ z :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : z ≠ 0)).mpr eq.ge
  have h32 : ¬32 ∣ z := by
    intro h
    have bad : 5 ≤ z.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : z ≠ 0)).mp h
    omega
  have ht := (PowerFive.transfer hn lo up hz hs).2
  rw [eq] at ht
  have hits (t : ℕ) (ha : n ≤ t) (hc : t ≤ n+7) : possible largeProduct t = true := by
    obtain ⟨p,d,pp,pd,ne,ep,ed⟩ := ht (t-n) (by omega)
    rw [Nat.add_sub_of_le ha] at ep ed
    have hp : p^4 ∣ t := (pp.pow_dvd_iff_le_factorization (by omega)).mpr ep.ge
    have hd : d^2 ∣ t := (pd.pow_dvd_iff_le_factorization (by omega)).mpr ed.ge
    have cap := baseBound (by omega) (by unfold top; omega) pp pd ne hp hd
    exact detects largeOK pp (fun h => inBases pp h cap) hp
  intro i hi
  by_cases h8 : 8 ∣ n+i
  · have he : n+i=z := by omega
    exact ⟨2,Nat.prime_two,by decide,by rw [he]; exact h16⟩
  obtain ⟨p,d,pp,pd,ne,ep,ed⟩ := ht i hi
  have hp : p^4 ∣ n+i := (pp.pow_dvd_iff_le_factorization (by omega)).mpr ep.ge
  refine ⟨p,pp,?_,hp⟩
  by_contra! big
  obtain ⟨r,pr,er⟩ := CubeGap.firstPower hs i hi
  have card := CubeGap.fourNeedsFour hn hx lo up hz eq hs
  rw [← CubeGap.sameCard (hs i hi)] at card
  have shape := CubeGap.sizes (by omega) (by omega) pp pd pr (by decide : 3 ≤ 4) ep ed er
  have cap := (shape.resolve_left (fun h => by omega)).2.2 le_rfl
  obtain ⟨a,b,la,lp,up',cert⟩ := checks p big (by omega)
  obtain ⟨hdiv,lm,_,_⟩ := CubeGap.strengthened (by omega) (by omega) pp pd pr
    (by decide : 3 ≤ 4) ep ed er
  obtain ⟨k,hk⟩ := hdiv
  let m := d^2*r*k
  have em : n+i=p^4*m := hk.trans (mul_assoc _ _ _)
  have pos : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
  have ml : 12 ≤ m := lm.trans (Nat.le_mul_of_pos_right _ pos)
  have nd : ¬8 ∣ m := fun div => h8 (by rw [em]; exact dvd_mul_of_dvd_right div _)
  have dv : d^2 ∣ m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  apply excludeInterval cert la lp up' pp cap ml nd pd dv
  · rw [← em]; unfold top; omega
  · rw [← em]; omega
  · rw [← em]; exact found (by omega) (by omega) lo up h16 hits

theorem noSmall (smallCert : low.all row = true)
    {n : ℕ} (hx : n ≤ 15629706728408103441368)
    (hz : ∃ z : ℕ, n ≤ z ∧ z ≤ n+7 ∧ 16 ∣ z)
    (hs : ∀ i < 8, ∃ p : ℕ, p.Prime ∧ p ≤ 40000 ∧ p^4 ∣ n+i) : False := by
  choose! f hf hb hd using hs
  have inj (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) (eq : f i = f j) : i = j := by
    have hq : 16 ≤ (f i)^4 := Nat.pow_le_pow_left (hf i hi).two_le 4
    have h' : (f i)^4 ∣ n+j := by rw [eq]; exact hd j hj
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · have := Nat.le_of_dvd (by omega : 0 < n+j - (n+i)) (Nat.dvd_sub h' (hd i hi))
      omega
    · have := Nat.le_of_dvd (by omega : 0 < n+i - (n+j)) (Nat.dvd_sub (hd i hi) h')
      omega
  obtain ⟨z,lo,up,dv⟩ := hz
  have memLow (a : ℕ) (ha : a < 8) (pa : 17 ≤ f a) : f a ∈ low :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (hb a ha)),
      good_of_prime (hf _ ha) pa (by have := hb a ha; omega)⟩
  have nearLow (a : ℕ) (ha : a < 8) : nearby smallProduct (n+a) = true := by
    apply found (by omega) (by omega) lo up dv
    intro t ht hu
    have h : t-n < 8 := by omega
    have he := hd (t-n) h
    rw [Nat.add_sub_of_le ht] at he
    exact detects smallOK (hf _ h) (memLow _ h) he
  have hin : Set.InjOn f (Finset.range 8 : Finset ℕ) := by
    intro a ha b hb eq
    exact inj _ (Finset.mem_range.mp ha) _ (Finset.mem_range.mp hb) eq
  obtain ⟨i,hi,j,hj,k,hk,l,hl,lk,kj,ji,pl,pk,pj⟩ := topFour hf hin
  have finish (a b : ℕ) (ha : a < 8) (hb' : b < 8) (ab : a < b)
      (pa : 17 ≤ f a) (pb : 17 ≤ f b) (ka : f k < f a) (kb : f k < f b) : False := by
    have hr := List.all_eq_true.mp smallCert _ (memLow a ha pa)
    unfold row at hr
    have ht := List.all_eq_true.mp hr _ (memLow b hb' pb)
    simp only [Bool.or_eq_true,Nat.beq_eq] at ht
    have ne : f a ≠ f b := fun e => ab.ne (inj a ha b hb' e)
    exact pair_sound pa pb (ht.resolve_left ne) (hd a ha) (hd b hb')
      (by omega) (by omega) (by unfold top; omega) (nearLow b hb')
      ⟨f k,f l,hf _ hk,hf _ hl,pk,pl,ka,kb,lk,⟨n+k,hd _ hk,by omega,by omega⟩,
        ⟨n+l,hd _ hl,by omega,by omega⟩⟩
  have ne : j ≠ i := fun h => ji.ne (congrArg f h)
  rcases lt_or_gt_of_ne ne with l|l
  · exact finish j i hj hi l pj (by omega) kj (by omega)
  · exact finish i j hi hj l (by omega) pj (by omega) kj

end PowerFour
