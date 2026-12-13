import FourExclude
import FiveBoundary

namespace PowerFour

def test : Bool := low.all row && high.all giant

theorem excluded (h : test = true) : ¬PowerFive.earlier 4 := by
  rintro ⟨n,z,hn,hx,lo,up,hz,eq,hs⟩
  have he : 4 ≤ z.factorization 2 := eq.ge
  have h16 : 16 ∣ z :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : z ≠ 0)).mpr he
  have ht := PowerFive.transfer hn lo up hz hs
  unfold test at h
  rw [Bool.and_eq_true] at h
  apply noWindow h.1 h.2 hn hx ⟨z,lo,up,h16⟩
  intro i hi
  obtain ⟨p,q,pp,pq,ne,ep,eq'⟩ := ht.2 i hi
  have hd : p^4 ∣ n+i :=
    (pp.pow_dvd_iff_le_factorization (by omega)).mpr (ep.symm ▸ he)
  have hf : q^2 ∣ n+i :=
    (pq.pow_dvd_iff_le_factorization (by omega)).mpr eq'.ge
  exact ⟨p,pp,baseBound (by omega) (by unfold top; omega) pp pq ne hd hf,hd⟩

theorem consequence :
    test = true → ¬PowerFive.earlier 3 → type_of% @OMA.S_oeis_a280074.main := by
  intro ht h
  exact PowerFive.consequence ⟨h,excluded ht⟩

end PowerFour
