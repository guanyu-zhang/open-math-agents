import CubeGap
import CubeBatch
import Signature

namespace CubeGap

/-- A large cube base with an independent square divisor. -/
def marked (u : ℕ) : Prop :=
  ∃ p d : ℕ, p.Prime ∧ d.Prime ∧ p ≠ d ∧ 2000000 < p ∧ p^3 ∣ u ∧ d^2 ∣ u

theorem fromMark {u : ℕ} (hu : 0 < u) (hub : u ≤ 15629706728408103441375)
    (h : marked u) :
    ∃ p m : ℕ, p.Prime ∧ 2000000 < p ∧ p < 16000000 ∧ m ∈ coeffs ∧ u=m*p^3 := by
  obtain ⟨p,d,hp,hd,ne,lp,hc,hs⟩ := h
  obtain ⟨up,m,hm,div,lm⟩ := EightSieve.cofactor_bound hu hub hp hd ne hc hs
  have um : m ≤ 1953 := by
    by_contra! hb
    have bad : 2000001^3 * 1954 ≤ u := by
      rw [hm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lp 3) hb
    omega
  exact ⟨p,m,hp,lp,up,included lm um hd.two_le div,hm.trans (Nat.mul_comm _ _)⟩

/-- Among any eight consecutive positive integers up to the endpoint,
at most one can carry a prime cube with base over two million together
with a square of a different prime. -/
theorem unique {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v)
    (ub : u ≤ 15629706728408103441375) (vb : v ≤ 15629706728408103441375)
    (h₁ : u ≤ v+7) (h₂ : v ≤ u+7) (h : marked u) (k : marked v) : u = v := by
  obtain ⟨p,m,hp,lp,up,hm,eu⟩ := fromMark hu ub h
  obtain ⟨q,n,hq,lq,uq,hn,ev⟩ := fromMark hv vb k
  by_cases ne : p = q
  · subst q
    have hit : p^3 ∣ u := by rw [eu]; exact dvd_mul_left _ _
    have hit' : p^3 ∣ v := by rw [ev]; exact dvd_mul_left _ _
    have wide : 2000001^3 ≤ p^3 := Nat.pow_le_pow_left lp 3
    rcases lt_trichotomy u v with lt|eq|gt
    · have := Nat.le_of_dvd (by omega : 0 < v-u) (Nat.dvd_sub hit' hit)
      omega
    · exact eq
    · have := Nat.le_of_dvd (by omega : 0 < u-v) (Nat.dvd_sub hit hit')
      omega
  exfalso
  rw [eu,ev] at h₁ h₂
  rcases le_total n m with le|le
  · obtain ⟨c,hc⟩ := certified m hm n hn le
    exact impossible hp hq ne lp lq uq h₁ h₂ hc
  · obtain ⟨c,hc⟩ := certified n hn m hm le
    exact impossible hq hp (Ne.symm ne) lq lp up h₂ h₁ hc

/-- The finite search left for the original lower bound can enforce
both the exact two-adic exponent and the preceding spacing theorem. -/
def remaining (e : ℕ) : Prop :=
  ∃ n z j : ℕ, 1 ≤ n ∧ n ≤ 15629706728408103441368 ∧ n ≤ z ∧ z ≤ n+7 ∧
    8 ∣ z ∧ z.factorization 2 = e ∧ j < 8 ∧
    (∀ i < 8, OMA.S_oeis_a280074.sig (n+i) = OMA.S_oeis_a280074.sig n) ∧
    (e = 4 → 4 ≤ n.primeFactors.card) ∧
    ∀ i < 8, ∃ p d r : ℕ, p.Prime ∧ d.Prime ∧ r.Prime ∧ p ≠ d ∧
      (n+i).factorization p = e ∧ (n+i).factorization d = 2 ∧
      (n+i).factorization r = 1 ∧ p^e*(d^2*r) ∣ n+i ∧ 12 ≤ d^2*r ∧
      p ≤ 10920852 ∧ (i = j ∨ p ≤ 2000000) ∧
      ((n.primeFactors.card = 3 ∧ n+i = p^e*(d^2*r)) ∨
      (4 ≤ n.primeFactors.card ∧ p ≤ 6386553 ∧ (4 ≤ e → p ≤ 127042)))

theorem reduce (e : ℕ) : PowerFive.earlier e ↔ remaining e := by
  constructor
  · rintro ⟨n,z,hn,hx,lo,hi,hz,he,hs⟩
    obtain ⟨ge,forced⟩ := PowerFive.transfer hn lo hi hz hs
    rw [he] at ge forced
    have one : ∃ j < 8, ∀ i < 8, marked (n+i) → i = j := by
      by_cases ex : ∃ j < 8, marked (n+j)
      · obtain ⟨j,hj,hm⟩ := ex
        refine ⟨j,hj,?_⟩
        intro i ii h
        have ht := unique (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) h hm
        omega
      · exact ⟨0,by decide,fun i ii h => (ex ⟨i,ii,h⟩).elim⟩
    obtain ⟨j,hj,one⟩ := one
    refine ⟨n,z,j,hn,hx,lo,hi,hz,he,hj,hs,?_,?_⟩
    · intro eq
      exact fourNeedsFour hn hx lo hi hz (he.trans eq) hs
    intro i hi'
    obtain ⟨p,d,hp,hd,ne,ep,ed⟩ := forced i hi'
    obtain ⟨r,pr,er⟩ := firstPower hs i hi'
    obtain ⟨div,low,cap,_⟩ := strengthened (by omega) (by omega) hp hd pr ge ep ed er
    have shape := sizes (by omega) (by omega) hp hd pr ge ep ed er
    rw [sameCard (hs i hi')] at shape
    refine ⟨p,d,r,hp,hd,pr,ne,ep,ed,er,div,low,cap,?_,shape⟩
    rcases le_or_gt p 2000000 with sml|big
    · exact .inr sml
    left
    apply one _ hi'
    refine ⟨p,d,hp,hd,ne,big,?_,?_⟩
    · exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by rw [ep]; exact ge)
    · exact (hd.pow_dvd_iff_le_factorization (by omega)).mpr ed.ge
  · rintro ⟨n,z,_,hn,hx,lo,hi,hz,he,_,hs,_⟩
    exact ⟨n,z,hn,hx,lo,hi,hz,he,hs⟩

theorem boundary :
    15629706728408103441368 < OMA.S_oeis_a280074.A034173 8 ↔
      ¬remaining 3 ∧ ¬remaining 4 := by
  rw [PowerFive.boundary, reduce 3, reduce 4]

theorem consequence :
    (¬remaining 3 ∧ ¬remaining 4) → type_of% @OMA.S_oeis_a280074.main := by
  intro h
  exact PowerFive.consequence (PowerFive.boundary.mp (boundary.mpr h))

end CubeGap
