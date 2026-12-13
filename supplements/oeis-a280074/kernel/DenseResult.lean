import DenseLogic
import DenseBatch
import Refinement

namespace PowerFour

def reduced : Bool :=
  low.all fun p => low.all fun q =>
    Nat.ble p 19 || Nat.ble q 19 || Nat.beq p q || pair p q

theorem noDense (smallCert : reduced = true)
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
  have hits (a : ℕ) (ha : a < 8) : possible smallProduct (n+a) = true :=
    detects smallOK (hf _ ha) (memLow _ ha) (hd _ ha)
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
      (pa : 19 < f a) (pb : 19 < f b) (ka : f k < f a) (kb : f k < f b) : False := by
    have hr := List.all_eq_true.mp smallCert _ (memLow a ha (by omega))
    have ht := List.all_eq_true.mp hr _ (memLow b hb' (by omega))
    simp only [Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,not_le.mpr pa,not_le.mpr pb,false_or] at ht
    have ne : f a ≠ f b := fun e => ab.ne (inj a ha b hb' e)
    exact pair_sound (by omega) (by omega) (ht.resolve_left ne) (hd a ha) (hd b hb')
      (by omega) (by omega) (by unfold top; omega) (nearLow b hb')
      ⟨f k,f l,hf _ hk,hf _ hl,pk,pl,ka,kb,lk,⟨n+k,hd _ hk,by omega,by omega⟩,
        ⟨n+l,hd _ hl,by omega,by omega⟩⟩
  by_cases big : 19 < f j
  · have ne : j ≠ i := fun h => ji.ne (congrArg f h)
    rcases lt_or_gt_of_ne ne with l|l
    · exact finish j i hj hi l big (by omega) kj (by omega)
    · exact finish i j hi hj l (by omega) big (by omega) kj
  have more (t : ℕ) (ht : t < 8) : ∃ a < 8, a ≠ t ∧ 19 < f a :=
    Dense.forceSecond (Dense.covered _ ht) (by unfold top; omega) (hits t ht) hf hd inj
  obtain ⟨a,ha,_,pa⟩ := more 0 (by decide)
  obtain ⟨b,hb',ne,pb⟩ := more a ha
  rcases lt_or_gt_of_ne ne with l|l
  · exact finish b a hb' ha l pb pa (by omega) (by omega)
  · exact finish a b ha hb' l pa pb (by omega) (by omega)

theorem excludeReduced (h : reduced = true) : ¬ PowerFive.earlier 4 := by
  rintro ⟨n,z,hn,hx,lo,up,hz,he,hs⟩
  have h16 : 16 ∣ z :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : z ≠ 0)).mpr he.ge
  exact noDense h hx ⟨z,lo,up,h16⟩ (restricted hn hx lo up hz he hs)

theorem reducedOfAll (h : low.all row = true) : reduced = true := by
  unfold reduced
  rw [List.all_eq_true]
  intro p hp
  have ht := List.all_eq_true.mp h p hp
  unfold row at ht
  rw [List.all_eq_true]
  intro q hq
  have hu := List.all_eq_true.mp ht q hq
  simp only [Bool.or_eq_true] at hu ⊢
  exact hu.imp_left Or.inr

theorem finalReduction :
    reduced = true → ¬ CubeGap.remaining 3 → type_of% @OMA.S_oeis_a280074.main := by
  intro ht hc
  exact PowerFive.consequence ⟨fun h => hc ((CubeGap.reduce 3).mp h), excludeReduced ht⟩

end PowerFour
