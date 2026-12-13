import OMAStatements.S_oeis_a280074
import Mathlib

/-!
OEIS A280074. Separate the two minima at length eight.
The three exclusions below do not assume a common prime signature.
They use the multiplicity at two in the unique multiple of eight.
For order four, the residue six modulo eight forces a fourth prime
in the common signature. This gives a bound of 127042 on the base.
For order three we retain the exact valuation two at every site.
https://oeis.org/A280074 and https://oeis.org/A034173
The two witnesses are respectively from the Left to Solve note
(2026-12-12, 10:29 UTC) and David Wasserman on OEIS (2019-01-05).
https://lefttosolve.com/p/oeis-a280074/agent.txt
-/

namespace OMA.R_oeis_a280074_R3
open OMA.S_oeis_a280074 (sd sig leastRunSd A034173)

/-- Two explicit runs give nonempty sets for both minima. -/
def H1 : Prop :=
  (∀ i : ℕ, i < 8 → sd (15629706728408103441368 + i) = 270) ∧
  (∀ i : ℕ, i < 8 → sig (108111092880293127811946663766147737122 + i) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ))

/-- The multiple of eight has order at least five at two. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 15629706728408103441368 →
    (∃ z : ℕ, n ≤ z ∧ z ≤ n+7 ∧ 32 ∣ z) →
    ¬ (∀ i < 8, ∃ p : ℕ, p.Prime ∧ p ≤ 20815 ∧ p^5 ∣ n+i)

/-- Every fourth power has a cofactor of size at least twelve
containing a prime square. -/
def H3 : Prop :=
  ∀ n z : ℕ, 1 ≤ n → n ≤ 15629706728408103441368 →
    n ≤ z → z ≤ n+7 → z % 32 = 16 →
    ¬ (∀ i < 8, ∃ p m d : ℕ, p.Prime ∧ p ≤ 127042 ∧ n+i = p^4*m ∧
      12 ≤ m ∧ d.Prime ∧ d^2 ∣ m)

/-- In the cube case, the square divisor in the cofactor has
exact order two at the corresponding position. -/
def H4 : Prop :=
  ∀ n z : ℕ, 1 ≤ n → n ≤ 15629706728408103441368 →
    n ≤ z → z ≤ n+7 → z % 16 = 8 →
    ¬ (∀ i < 8, ∃ p m d : ℕ, p.Prime ∧ p ≤ 10920852 ∧ n+i = p^3*m ∧
      12 ≤ m ∧ d.Prime ∧ d^2 ∣ m ∧ (n+i).factorization d = 2)

theorem mem_sig_of_dvd {n : ℕ} (hn : n ≠ 0) (hd : 2 ∣ n) :
    n.factorization 2 ∈ sig n :=
  Multiset.mem_map.mpr ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn⟩,rfl⟩

theorem bounds (h : H1) :
    (1 ≤ leastRunSd 8 ∧ leastRunSd 8 ≤ 15629706728408103441368) ∧
    (1 ≤ A034173 8 ∧ A034173 8 ≤ 108111092880293127811946663766147737122 ∧ ∀ i : ℕ, i < 8 → sig (A034173 8+i) = sig (A034173 8)) := by
  have hx : 15629706728408103441368 ∈ {n : ℕ | 1 ≤ n ∧ ∀ i < 8, sd (n+i) = sd n} :=
    ⟨by decide, fun i hi => (h.1 i hi).trans (h.1 0 (by decide)).symm⟩
  have hy : 108111092880293127811946663766147737122 ∈ {n : ℕ | 1 ≤ n ∧ ∀ i < 8, sig (n+i) = sig n} :=
    ⟨by decide, fun i hi => (h.2 i hi).trans (h.2 0 (by decide)).symm⟩
  exact ⟨⟨(Nat.sInf_mem ⟨_,hx⟩).1, Nat.sInf_le hx⟩,
    (Nat.sInf_mem ⟨_,hy⟩).1, Nat.sInf_le hy, (Nat.sInf_mem ⟨_,hy⟩).2⟩

theorem transfer {n z : ℕ} (hn : 1 ≤ n) (lo : n ≤ z) (up : z ≤ n+7)
    (hz : 8 ∣ z) (hs : ∀ i < 8, sig (n+i) = sig n) :
    3 ≤ z.factorization 2 ∧ ∀ i < 8, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      (n+i).factorization p = z.factorization 2 ∧ (n+i).factorization q = 2 := by
  have he : 3 ≤ z.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hz
  obtain ⟨b,hb,h4,hnot⟩ : ∃ b : ℕ, b < 8 ∧ 2^2 ∣ n+b ∧ ¬2^3 ∣ n+b :=
    ⟨(12 - n%8)%8, by omega, by norm_num; omega, by norm_num; omega⟩
  have eq : (n+b).factorization 2 = 2 := by
    have ht := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+b ≠ 0)).mp h4
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+b ≠ 0)] at hnot
    omega
  have hz' : sig z = sig n := by
    simpa only [Nat.add_sub_of_le lo] using hs (z-n) (by omega)
  refine ⟨he,?_⟩
  intro i hi
  have hm : z.factorization 2 ∈ sig (n+i) := by
    rw [hs i hi, ← hz']
    exact mem_sig_of_dvd (by omega) (dvd_trans (by decide : 2 ∣ 8) hz)
  have ht : 2 ∈ sig (n+i) := by
    rw [hs i hi, ← hs b hb, ← eq]
    exact mem_sig_of_dvd (by omega) (dvd_trans (by decide : 2 ∣ 2^2) h4)
  obtain ⟨p,hp,ep⟩ := Multiset.mem_map.mp hm
  obtain ⟨q,hq,eq'⟩ := Multiset.mem_map.mp ht
  refine ⟨p,q,Nat.prime_of_mem_primeFactors hp,Nat.prime_of_mem_primeFactors hq,?_,ep,eq'⟩
  intro h
  subst q
  exact (by decide : ¬ (3:ℕ) ≤ 2) (by rw [← eq', ep]; exact he)

theorem baseBound {u p q : ℕ} (hu : 0 < u) (ub : u ≤ 15629706728408103441375)
    (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (hp : p^5 ∣ u) (hq : q^2 ∣ u) :
    p ≤ 20815 := by
  have hd := ((Nat.coprime_primes pp pq).mpr ne).pow 5 2
  have hl := Nat.le_of_dvd hu (hd.mul_dvd_of_dvd_of_dvd hp hq)
  by_contra! he
  have : 20816^5 * 2^2 ≤ u := le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left he 5) (Nat.pow_le_pow_left pq.two_le 2)) hl
  omega

/-- A position congruent to two modulo four forces a first power at every position. -/
theorem firstPower {n : ℕ} (hs : ∀ i < 8, sig (n+i) = sig n)
    (i : ℕ) (hi : i < 8) : ∃ r : ℕ, r.Prime ∧ (n+i).factorization r = 1 := by
  obtain ⟨a,ha,h₂,h₄⟩ : ∃ a : ℕ, a < 8 ∧ 2 ∣ n+a ∧ ¬2^2 ∣ n+a :=
    ⟨(6 - n%4)%4, by omega, by omega, by norm_num; omega⟩
  have eq : (n+a).factorization 2 = 1 := by
    have hd : 2^1 ∣ n+a := by simpa using h₂
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+a ≠ 0)] at hd h₄
    omega
  have hm : 1 ∈ sig (n+i) := by
    rw [hs i hi, ← hs a ha, ← eq]
    exact mem_sig_of_dvd (by omega) h₂
  obtain ⟨r,hr,he⟩ := Multiset.mem_map.mp hm
  exact ⟨r,Nat.prime_of_mem_primeFactors hr,he⟩

theorem strengthened {u p d r e : ℕ} (hu : 0 < u) (ub : u ≤ 15629706728408103441375)
    (pp : p.Prime) (pd : d.Prime) (pr : r.Prime) (he : 3 ≤ e)
    (ep : u.factorization p = e) (ed : u.factorization d = 2)
    (er : u.factorization r = 1) :
    p^e*(d^2*r) ∣ u ∧ 12 ≤ d^2*r ∧ p ≤ 10920852 ∧ (4 ≤ e → p ≤ 189973) := by
  have hp : p^e ∣ u := (pp.pow_dvd_iff_le_factorization hu.ne').mpr ep.ge
  have hd : d^2 ∣ u := (pd.pow_dvd_iff_le_factorization hu.ne').mpr ed.ge
  have hr : r ∣ u := by
    have ht : r^1 ∣ u := (pr.pow_dvd_iff_le_factorization hu.ne').mpr er.ge
    simpa using ht
  have anti : p ≠ d := by rintro rfl; omega
  have diff : p ≠ r := by rintro rfl; omega
  have neq : d ≠ r := by rintro rfl; omega
  have h₁ := ((Nat.coprime_primes pd pr).mpr neq).pow_left 2
  have h₂ := (((Nat.coprime_primes pp pd).mpr anti).pow_right 2).mul_right
    ((Nat.coprime_primes pp pr).mpr diff)
  have div := (h₂.pow_left e).mul_dvd_of_dvd_of_dvd hp (h₁.mul_dvd_of_dvd_of_dvd hd hr)
  have lo : 12 ≤ d^2*r := by
    have hl := pd.two_le
    have hr' := pr.two_le
    by_cases h : d = 2
    · rw [h]
      exact Nat.mul_le_mul_left (2^2) (show 3 ≤ r by omega)
    · exact le_trans (by decide : 12 ≤ 3^2*2)
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hr')
  refine ⟨div,lo,?_,?_⟩
  · by_contra! h
    have bad : 10920853^3 * 12 ≤ u := le_trans
      (Nat.mul_le_mul ((Nat.pow_le_pow_left h 3).trans
        (Nat.pow_le_pow_right pp.pos he)) lo) (Nat.le_of_dvd hu div)
    omega
  · intro h₄
    by_contra! h
    have bad : 189974^4 * 12 ≤ u := le_trans
      (Nat.mul_le_mul ((Nat.pow_le_pow_left h 4).trans
        (Nat.pow_le_pow_right pp.pos h₄)) lo) (Nat.le_of_dvd hu div)
    omega

theorem minThree {d r b : ℕ} (hd : d.Prime) (hr : r.Prime) (hb : b.Prime)
    (h₁ : d ≠ r) (h₂ : d ≠ b) (h₃ : r ≠ b) : 60 ≤ d^2*r*b := by
  have dl := hd.two_le
  have rl := hr.two_le
  have bl := hb.two_le
  have r4 : r ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hr
  have b4 : b ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hb
  rw [mul_assoc]
  rcases lt_or_ge d 3 with h|h
  · have w : 15 ≤ r*b := by
      by_cases a : r < b
      · exact Nat.mul_le_mul (show 3 ≤ r by omega) (show 5 ≤ b by omega)
      exact Nat.mul_le_mul (show 5 ≤ r by omega) (show 3 ≤ b by omega)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left dl 2) w
  rcases lt_or_ge d 4 with h'|h'
  · have w : 10 ≤ r*b := by
      by_cases a : r < b
      · exact Nat.mul_le_mul rl (show 5 ≤ b by omega)
      exact Nat.mul_le_mul (show 5 ≤ r by omega) bl
    exact le_trans (by decide : 60 ≤ 3^2*10) (Nat.mul_le_mul (Nat.pow_le_pow_left h 2) w)
  exact le_trans (by decide : 60 ≤ 4^2*(2*2)) (Nat.mul_le_mul
    (Nat.pow_le_pow_left h' 2) (Nat.mul_le_mul rl bl))

theorem sizes {u p d r e : ℕ} (hu : 0 < u) (ub : u ≤ 15629706728408103441375)
    (pp : p.Prime) (pd : d.Prime) (pr : r.Prime) (he : 3 ≤ e)
    (ep : u.factorization p = e) (ed : u.factorization d = 2)
    (er : u.factorization r = 1) :
    (u.primeFactors.card = 3 ∧ u = p^e*(d^2*r)) ∨
    (4 ≤ u.primeFactors.card ∧ p ≤ 6386553 ∧ (4 ≤ e → p ≤ 127042)) := by
  have a : p ≠ d := by rintro rfl; omega
  have b : p ≠ r := by rintro rfl; omega
  have c : d ≠ r := by rintro rfl; omega
  have inside (v : ℕ) (hv : v.Prime) (ht : 1 ≤ u.factorization v) :
      v ∈ u.primeFactors := by
    have dvd : v^1 ∣ u := (hv.pow_dvd_iff_le_factorization hu.ne').mpr ht
    exact Nat.mem_primeFactors.mpr ⟨hv,by simpa using dvd,hu.ne'⟩
  let S : Finset ℕ := {p,d,r}
  have sub : S ⊆ u.primeFactors := by
    have hp := inside p pp (by omega)
    have hd := inside d pd (by omega)
    have hr := inside r pr (by omega)
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have cc : S.card = 3 := by simp [S,a,b,c]
  rcases eq_or_ne S u.primeFactors with h|h
  · left
    refine ⟨h ▸ cc,?_⟩
    have eq := Nat.prod_primeFactors_pow_factorization hu.ne'
    rw [← h] at eq
    simpa [S,a,b,c,ep,ed,er] using eq
  right
  have strict : S ⊂ u.primeFactors := ⟨sub,fun h' => h (Finset.Subset.antisymm sub h')⟩
  obtain ⟨f,hf,ne⟩ := Finset.exists_of_ssubset strict
  have pf := Nat.prime_of_mem_primeFactors hf
  simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at ne
  have low := minThree pd pr pf c (Ne.symm ne.2.1) (Ne.symm ne.2.2)
  have rel := (((Nat.coprime_primes pf pp).mpr ne.1).pow_right e).mul_right
    ((((Nat.coprime_primes pf pd).mpr ne.2.1).pow_right 2).mul_right
      ((Nat.coprime_primes pf pr).mpr ne.2.2))
  have hdiv := (strengthened hu ub pp pd pr he ep ed er).1
  have w := rel.symm.mul_dvd_of_dvd_of_dvd hdiv (Nat.dvd_of_mem_primeFactors hf)
  have hle := (Nat.le_of_dvd hu w).trans ub
  rw [mul_assoc] at hle
  have card := Finset.card_lt_card strict
  refine ⟨by omega,?_,?_⟩
  · by_contra! hx
    have : 6386554^3 * 60 ≤ 15629706728408103441375 :=
      le_trans (Nat.mul_le_mul ((Nat.pow_le_pow_left hx 3).trans
        (Nat.pow_le_pow_right pp.pos he)) low) hle
    omega
  · intro h4
    by_contra! hx
    have : 127043^4 * 60 ≤ 15629706728408103441375 :=
      le_trans (Nat.mul_le_mul ((Nat.pow_le_pow_left hx 4).trans
        (Nat.pow_le_pow_right pp.pos h4)) low) hle
    omega

theorem sameCard {u v : ℕ} (h : sig u = sig v) : u.primeFactors.card = v.primeFactors.card := by
  simpa [sig] using congrArg Multiset.card h

theorem fourNeedsFour {n z : ℕ} (hn : 1 ≤ n) (hx : n ≤ 15629706728408103441368)
    (lo : n ≤ z) (hi : z ≤ n+7) (hz : 8 ∣ z) (he : z.factorization 2 = 4)
    (hs : ∀ i < 8, sig (n+i) = sig n) : 4 ≤ n.primeFactors.card := by
  obtain ⟨i,ii,h6⟩ : ∃ i < 8, (n+i)%8 = 6 := ⟨(14 - n%8)%8,by omega,by omega⟩
  have ht := (transfer hn lo hi hz hs).2 i ii
  rw [he] at ht
  obtain ⟨p,d,pp,pd,_,ep,ed⟩ := ht
  have er : (n+i).factorization 2 = 1 := by
    have a : 2^1 ∣ n+i := by norm_num; omega
    have b : ¬2^2 ∣ n+i := by norm_num; omega
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+i ≠ 0)] at a b
    omega
  rw [← sameCard (hs i ii)]
  rcases sizes (by omega) (by omega) pp pd Nat.prime_two (by decide : 3 ≤ 4) ep ed er with h|h
  · have eq : n+i = 2*(p^2*d)^2 := h.2.trans (by ring)
    have sq (t : ℕ) : (2*t^2)%8 ≠ 6 := by
      rw [show 2*t^2=2*(t*t) by ring, Nat.mul_mod, Nat.mul_mod t t]
      have v : t%8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases t%8 <;> decide
    rw [eq] at h6
    exact (sq _ h6).elim
  · exact h.1


theorem exclude (n : ℕ) (b : 1 ≤ n) (hx : n ≤ 15629706728408103441368)
    (d : ∀ i < 8, sig (n+i) = sig n) (five : H2) (four : H3) (three : H4) : False := by
  let z := n+(8-n%8)%8
  have lo : n ≤ z := by unfold z; omega
  have hi : z ≤ n+7 := by unfold z; omega
  have hz : 8 ∣ z := by unfold z; omega
  obtain ⟨he,t⟩ := transfer b lo hi hz d
  by_cases big : 5 ≤ z.factorization 2
  · have h32 : 32 ∣ z :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : z ≠ 0)).mpr big
    apply five n b hx ⟨z,lo,hi,h32⟩
    intro i h
    obtain ⟨p,q,pp,pq,ne,ep,eq⟩ := t i h
    have hp : p^5 ∣ n+i := (pp.pow_dvd_iff_le_factorization (by omega)).mpr (ep.symm ▸ big)
    have hq : q^2 ∣ n+i := (pq.pow_dvd_iff_le_factorization (by omega)).mpr eq.ge
    exact ⟨p,pp,baseBound (by omega) (by omega) pp pq ne hp hq,hp⟩
  have ord (k : ℕ) : 2^k ∣ z ↔ k ≤ z.factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (by omega)
  have h32 : ¬32 ∣ z := mt (ord 5).mp big
  rcases (show z.factorization 2 = 4 ∨ z.factorization 2 = 3 by omega) with f | g
  · have h16 : 16 ∣ z := (ord 4).mpr f.ge
    apply four n z b hx lo hi (by omega)
    intro i h
    obtain ⟨p,q,pp,pq,_,ep,eq⟩ := t i h
    obtain ⟨r,pr,er⟩ := firstPower d i h
    have ep' := ep.trans f
    have card := fourNeedsFour b hx lo hi hz f d
    rw [← sameCard (d i h)] at card
    have shape := sizes (by omega) (by omega) pp pq pr (by decide : 3 ≤ 4) ep' eq er
    have cap := (shape.resolve_left (fun u => by omega)).2.2 le_rfl
    obtain ⟨⟨k,hk⟩,lm,_⟩ := strengthened (by omega) (by omega) pp pq pr
      (by decide : 3 ≤ 4) ep' eq er
    have pos : 0 < k := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at hk; omega)
    exact ⟨p,q^2*r*k,q,pp,cap,hk.trans (mul_assoc _ _ _),lm.trans (Nat.le_mul_of_pos_right _ pos),
      pq,dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩
  · have h16 : ¬16 ∣ z := mt (ord 4).mp (by omega)
    apply three n z b hx lo hi (by omega)
    intro i h
    obtain ⟨p,q,pp,pq,_,ep,eq⟩ := t i h
    obtain ⟨r,pr,er⟩ := firstPower d i h
    obtain ⟨⟨k,hk⟩,lm,cap,_⟩ := strengthened (by omega) (by omega) pp pq pr
      (by decide : 3 ≤ 3) (ep.trans g) eq er
    have pos : 0 < k := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at hk; omega)
    exact ⟨p,q^2*r*k,q,pp,cap,hk.trans (mul_assoc _ _ _),lm.trans (Nat.le_mul_of_pos_right _ pos),
      pq,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,eq⟩

theorem separation (w : H1) (five : H2) (four : H3) (three : H4) :
    leastRunSd 8 ≤ 15629706728408103441368 ∧ 15629706728408103441368 < A034173 8 ∧
    A034173 8 ≤ 108111092880293127811946663766147737122 := by
  obtain ⟨⟨_,a⟩,b,c,d⟩ := bounds w
  refine ⟨a,lt_of_not_ge ?_,c⟩
  intro hx
  exact exclude _ b hx d five four three

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a280074.main := by
  intro w h2 h3 h4
  obtain ⟨a,b,_⟩ := separation w h2 h3 h4
  exact ⟨8,by decide,ne_of_lt (lt_of_le_of_lt a b)⟩

end OMA.R_oeis_a280074_R3
