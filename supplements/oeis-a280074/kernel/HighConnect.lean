import HighGap
import ThreeCases

namespace BigPair
open Cubic

theorem local_pass {x y p q : ℕ} (lt : q < p) (lq : 3 ≤ q)
    (vx : p^3 ∣ x) (vy : q^3 ∣ y) (up : x ≤ top) (ne : x ≠ y)
    (d₁ : x ≤ y+7) (d₂ : y ≤ x+7) (h : validPair p q) :
    localCheck true (below q) (x+7) (128 ||| (1 <<< (x+7-y))) = true := by
  rcases h with inside|direct
  · exact (gap (by omega) lq inside vx vy up ne d₁ d₂).elim
  obtain ⟨k,rfl⟩ := vx
  have hl : k ≤ top/p^3 := by
    rw [Nat.le_div_iff_mul_le (pow_pos (by omega) _),mul_comm]
    exact up
  exact pair_test lq hl vy (Ne.symm ne) d₂ d₁ direct

theorem no_assignment {n z x y e : ℕ} {g : ℕ → ℕ}
    (a : Assignment n z g) (hx : site n z x) (hy : site n z y)
    (lt : g y < g x)
    (rest : ∀ u, site n z u → u ≠ e → u ≠ x → u ≠ y → g u < g y)
    (ok : validPair (g x) (g y)) : False := by
  have px := a.assigned x hx
  have py := a.assigned y hy
  obtain ⟨lx,ux,_⟩ := hx
  obtain ⟨ly,uy,_⟩ := hy
  have ne : y ≠ x := fun h => lt.ne (congrArg g h)
  have seen := local_pass lt py.low px.cube py.cube (ux.trans a.cap)
    (Ne.symm ne) (by omega) (by omega) ok
  apply a.toNecessary.accepted
  refine detects (e:=e) (by omega) (by omega) a.lower a.upper a.phase ?_ seen
  intro u lu uu nz he
  have hu : site n z u := ⟨lu,uu,nz⟩
  by_cases bx : u=x
  · exact .inl (add_bit.mpr (.inl ((anchorBit (by omega)).mpr bx)))
  by_cases by' : u=y
  · exact .inl (add_bit.mpr (.inr (by rw [by'])))
  have pu := a.assigned u hu
  exact Or.inr ⟨g u,lower_mem pu.low pu.prime (rest _ hu (he rfl) bx by'),pu.low,pu.cube⟩

end BigPair
