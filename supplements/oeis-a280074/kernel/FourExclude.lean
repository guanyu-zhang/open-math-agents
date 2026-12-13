import FourPair
import FourCovers
import Consequence

namespace PowerFour

theorem topFour {f : ℕ → ℕ} (hp : ∀ i < 8, (f i).Prime)
    (hin : Set.InjOn f (Finset.range 8 : Finset ℕ)) :
    ∃ i < 8, ∃ j < 8, ∃ k < 8, ∃ l < 8,
      f l < f k ∧ f k < f j ∧ f j < f i ∧ 11 ≤ f l ∧ 13 ≤ f k ∧ 17 ≤ f j := by
  let A := Finset.range 8
  have ca : A.card = 8 := Finset.card_range _
  obtain ⟨i,hi,mi⟩ := Finset.exists_max_image A f (Finset.card_pos.mp (by omega))
  let B := A.erase i
  have cb : B.card = 7 := by unfold B; rw [Finset.card_erase_of_mem hi, ca]
  obtain ⟨j,hj,mj⟩ := Finset.exists_max_image B f (Finset.card_pos.mp (by omega))
  let C := B.erase j
  have cc : C.card = 6 := by unfold C; rw [Finset.card_erase_of_mem hj, cb]
  obtain ⟨k,hk,mk⟩ := Finset.exists_max_image C f (Finset.card_pos.mp (by omega))
  let D := C.erase k
  have cd : D.card = 5 := by unfold D; rw [Finset.card_erase_of_mem hk, cc]
  obtain ⟨l,hl,ml⟩ := Finset.exists_max_image D f (Finset.card_pos.mp (by omega))
  have bs : B ⊆ A := Finset.erase_subset _ _
  have cs : C ⊆ B := Finset.erase_subset _ _
  have ds : D ⊆ C := Finset.erase_subset _ _
  have da : D ⊆ A := fun _ ht => bs (cs (ds ht))
  have hj' : j < 8 := Finset.mem_range.mp (bs hj)
  have hk' : k < 8 := Finset.mem_range.mp (bs (cs hk))
  have ji : f j < f i := lt_of_le_of_ne (mi _ (bs hj))
    (fun e => (Finset.mem_erase.mp hj).1 (hin (bs hj) hi e))
  have kj : f k < f j := lt_of_le_of_ne (mj _ (cs hk))
    (fun e => (Finset.mem_erase.mp hk).1 (hin (bs (cs hk)) (bs hj) e))
  have lk : f l < f k := lt_of_le_of_ne (mk _ (ds hl))
    (fun e => (Finset.mem_erase.mp hl).1 (hin (da hl) (bs (cs hk)) e))
  have pl : 11 ≤ f l := by
    by_contra! h
    let small : Finset ℕ := {2,3,5,7}
    have maps : Set.MapsTo f D small := by
      intro a ha
      have ma := ml a ha
      have t : ∀ n < 11, Nat.Prime n → n ∈ ({2,3,5,7} : Finset ℕ) := by decide +kernel
      exact t _ (by omega) (hp _ (Finset.mem_range.mp (da ha)))
    have hall : Set.InjOn f D := fun _ ha _ hb => hin (da ha) (da hb)
    have card := Finset.card_le_card_of_injOn f maps hall
    have c : small.card = 4 := by unfold small; decide
    omega
  have pk : 13 ≤ f k := by
    by_contra! h
    have t : ∀ n < 13, 11 < n → ¬ Nat.Prime n := by decide +kernel
    exact t _ h (by omega) (hp k hk')
  have pj : 17 ≤ f j := by
    by_contra! h
    have t : ∀ n < 17, 13 < n → ¬ Nat.Prime n := by decide +kernel
    exact t _ h (by omega) (hp j hj')
  exact ⟨i,Finset.mem_range.mp hi,j,hj',k,hk',l,Finset.mem_range.mp (da hl),
    lk,kj,ji,pl,pk,pj⟩

theorem noWindow (smallCert : low.all row = true) (bigCert : high.all giant = true)
    {n : ℕ} (hn : 1 ≤ n) (hx : n ≤ 15629706728408103441368)
    (hz : ∃ z : ℕ, n ≤ z ∧ z ≤ n+7 ∧ 16 ∣ z)
    (hs : ∀ i < 8, ∃ p : ℕ, p.Prime ∧ p ≤ 250018 ∧ p^4 ∣ n+i) : False := by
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
  have hits (t : ℕ) (ha : n ≤ t) (hc : t ≤ n+7) : possible largeProduct t = true := by
    have ht : t-n < 8 := by omega
    have he := hd (t-n) ht
    rw [Nat.add_sub_of_le ha] at he
    exact detects largeOK (hf _ ht) (fun h => inBases (hf _ ht) h (hb _ ht)) he
  have near (a : ℕ) (ha : a < 8) : nearby largeProduct (n+a) = true :=
    found (by omega) (by omega) lo up dv hits
  have memLow (a : ℕ) (ha : a < 8) (pa : 17 ≤ f a) : f a ∈ low := by
    have h := inBases (hf a ha) pa (hb a ha)
    rcases List.mem_append.mp h with h|h
    · exact h
    exfalso
    have sweepOk := List.all_eq_true.mp bigCert _ h
    unfold giant at sweepOk
    obtain ⟨u,hu⟩ := hd a ha
    cases u with
    | zero => simp at hu; omega
    | succ v =>
      rw [Nat.mul_succ,add_comm ((f a)^4*v)] at hu
      have H : n+a ≤ top := by unfold top; omega
      have N := near a ha
      rw [hu] at H N
      exact sweep_sound (pow_pos (hf a ha).pos 4) sweepOk H N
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

theorem baseBound {u p q : ℕ} (hu : 0 < u) (ub : u ≤ top)
    (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (hp : p^4 ∣ u) (hq : q^2 ∣ u) :
    p ≤ 250018 := by
  have hd := ((Nat.coprime_primes pp pq).mpr ne).pow 4 2
  have hl := Nat.le_of_dvd hu (hd.mul_dvd_of_dvd_of_dvd hp hq)
  by_contra! he
  have : 250019^4 * 2^2 ≤ u := le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left he 4) (Nat.pow_le_pow_left pq.two_le 2)) hl
  unfold top at ub
  omega

end PowerFour
