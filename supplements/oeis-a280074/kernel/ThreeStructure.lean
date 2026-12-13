import ThreeWalk
import ThreeConnect
import CubeTransfer
import MidGap

namespace Cubic

structure Base (y p : ℕ) : Prop where
  prime : p.Prime
  low : 3 ≤ p
  high : p ≤ 10920852
  cube : p^3 ∣ y
  giant : 1200000 < p → ∃ m ∈ MidCube.coeffs, y = p^3*m

structure Assignment (n z : ℕ) (g : ℕ → ℕ) : Prop extends Necessary n z where
  assigned : ∀ y, site n z y → Base y (g y)

theorem assign (h : CubeGap.remaining 3) : ∃ n z g, Assignment n z g := by
  obtain ⟨n,z,j,hn,hx,lz,uz,hz,ez,_,_,_,hits⟩ := h
  have nv : ¬16 ∣ z := by
    intro bad
    have t : 4 ≤ z.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : z ≠ 0)).mp bad
    omega
  have base : Necessary n z := by
    refine ⟨hn,by unfold top; omega,lz,uz,by omega,?_⟩
    intro i hi
    obtain ⟨p,d,r,pp,pd,pr,_,_,ed,_⟩ := hits i hi
    exact ⟨d,pd,ed⟩
  have hb (y : ℕ) (s : site n z y) : ∃ p, Base y p := by
    obtain ⟨ly,uy,ne⟩ := s
    have nd : ¬ 8 ∣ y := by omega
    obtain ⟨p,d,r,pp,pd,pr,_,ep,ed,er,div,lm,cap,_⟩ := hits (y-n) (by omega)
    rw [Nat.add_sub_of_le ly] at div ep
    have hc : p^3 ∣ y := dvd_trans (dvd_mul_right _ _) div
    have hl : 3 ≤ p := by
      have := pp.two_le
      by_contra! lt
      rw [show p=2 by omega] at hc
      exact nd hc
    refine ⟨p,pp,hl,cap,hc,?_⟩
    intro huge
    obtain ⟨k,hk⟩ := div
    let m := d^2*r*k
    have hy : y=p^3*m := hk.trans (mul_assoc _ _ _)
    have hpk : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
    have ml : 12 ≤ m := lm.trans (Nat.le_mul_of_pos_right _ hpk)
    have mu : m ≤ 9044 := by
      by_contra! h
      have : 1200001^3*9045 ≤ y := hy.symm ▸ Nat.mul_le_mul (Nat.pow_le_pow_left huge 3) h
      omega
    have m8 : ¬ 8 ∣ m := fun hd => nd (hy.symm ▸ dvd_mul_of_dvd_right hd _)
    have dv : d^2 ∣ m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact ⟨m,MidCube.included ml mu m8 pd dv,hy⟩
  choose! g hg using hb
  exact ⟨n,z,g,base,hg⟩

namespace Assignment
variable {n z : ℕ} {g : ℕ → ℕ}

theorem inj (a : Assignment n z g) {y w : ℕ} (hy : site n z y) (hw : site n z w)
    (eq : g y=g w) : y=w := by
  have h := a.assigned y hy
  exact unique_site hy hw h.low h.cube (by rw [eq]; exact (a.assigned w hw).cube)

theorem oneLarge (a : Assignment n z g) (cert : MidCube.certifiedRows MidCube.coeffs)
    {y w : ℕ} (hy : site n z y) (hw : site n z w)
    (h : 1200000 < g y) (k : 1200000 < g w) : y=w := by
  by_contra ne
  have ng : g y ≠ g w := fun e => ne (a.inj hy hw e)
  have py := a.assigned y hy
  have pw := a.assigned w hw
  obtain ⟨m,hm,em⟩ := py.giant h
  obtain ⟨r,hr,er⟩ := pw.giant k
  have ym : m*(g y)^3 = y := (mul_comm _ _).trans em.symm
  have wr : r*(g w)^3 = w := (mul_comm _ _).trans er.symm
  have uy := py.high
  have uw := pw.high
  unfold site at hy hw
  rcases le_total r m with l|l
  · obtain ⟨c,hc⟩ := cert _ hm _ hr l
    exact MidCube.impossible py.prime pw.prime ng h k (by omega)
      (by rw [ym,wr]; omega) (by rw [ym,wr]; omega) hc
  obtain ⟨c,hc⟩ := cert _ hr _ hm l
  exact MidCube.impossible pw.prime py.prime ng.symm k h (by omega)
    (by rw [ym,wr]; omega) (by rw [ym,wr]; omega) hc

end Assignment

def sites (n z : ℕ) : Finset ℕ := (Finset.Icc n (n+7)).erase z

theorem in_sites {n z y : ℕ} : y ∈ sites n z ↔ site n z y := by
  simp only [sites,Finset.mem_erase,Finset.mem_Icc,site]
  tauto

theorem seven {n z : ℕ} (a : Necessary n z) : (sites n z).card = 7 := by
  have he : z ∈ Finset.Icc n (n+7) := Finset.mem_Icc.mpr ⟨a.lower,a.upper⟩
  rw [sites,Finset.card_erase_of_mem he,Nat.card_Icc]
  omega

end Cubic
