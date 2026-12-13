import TopCover
import TopLemma
import Integrated

namespace PowerFour

open OMA.S_oeis_a280074 (sig A034173)

/-- All large bases are discharged inside the kernel. -/
theorem restricted {n z : ℕ}
    (hn : 1 ≤ n) (hx : n ≤ 15629706728408103441368)
    (lo : n ≤ z) (up : z ≤ n+7) (hz : 8 ∣ z) (eq : z.factorization 2 = 4)
    (hs : ∀ i < 8, sig (n+i) = sig n) :
    ∀ i < 8, ∃ p : ℕ, p.Prime ∧ p ≤ 40000 ∧ p^4 ∣ n+i :=
  bounded cover hn hx lo up hz eq hs

theorem excludeOfRows (h : low.all row = true) : ¬ PowerFive.earlier 4 := by
  rintro ⟨n,z,hn,hx,lo,up,hz,he,hs⟩
  have h16 : 16 ∣ z :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : z ≠ 0)).mpr he.ge
  exact noSmall h hx ⟨z,lo,up,h16⟩ (restricted hn hx lo up hz he hs)

/-- Exact residual criterion for the strict lower bound, with the
large-base portion of the fourth-power search removed. -/
theorem residual :
    15629706728408103441368 < A034173 8 ↔
      ¬CubeGap.remaining 3 ∧ ¬(low.all row = false ∧ CubeGap.remaining 4) := by
  rw [CubeGap.boundary]
  have hf : CubeGap.remaining 4 → low.all row = false := by
    intro h
    cases eq : low.all row with
    | false => rfl
    | true => exact (excludeOfRows eq ((CubeGap.reduce 4).mpr h)).elim
  exact ⟨fun h => ⟨h.1,fun h' => h.2 h'.2⟩,fun h => ⟨h.1,fun hr => h.2 ⟨hf hr,hr⟩⟩⟩

theorem sufficient :
    low.all row = true → ¬ CubeGap.remaining 3 → type_of% @OMA.S_oeis_a280074.main := by
  intro ht hc
  exact PowerFive.consequence ⟨fun h => hc ((CubeGap.reduce 3).mp h),excludeOfRows ht⟩

end PowerFour
