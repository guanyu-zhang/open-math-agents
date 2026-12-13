import OMAReductions.R_oeis_a280074_R3
import CubicResult

namespace A280074.Steps
open OMA.R_oeis_a280074_R3 (H1 H2 H3 H4)

theorem witnesses : H1 := RunCertificates.runs

theorem fifth : H2 := by
  intro n hn hx hz hits
  exact PowerFive.noWindow PowerFive.checklow PowerFive.checkhigh hn hx hz hits

open PowerFour in
theorem fourth : H3 := by
  intro n z hn hx lo hi hz hits
  have h16 : 16 ∣ z := by omega
  have good (t : ℕ) (l : n ≤ t) (u : t ≤ n+7) : possible largeProduct t = true := by
    obtain ⟨p,m,d,pp,cp,e,_⟩ := hits (t-n) (by omega)
    rw [Nat.add_sub_of_le l] at e
    exact detects largeOK pp (fun h => inBases pp h (by omega)) ⟨m,e⟩
  apply noDense checked hx ⟨z,lo,hi,h16⟩
  intro i h
  by_cases v : 8 ∣ n+i
  · have e : n+i = z := by omega
    exact ⟨2,Nat.prime_two,by decide,by rw [e]; exact h16⟩
  obtain ⟨p,m,d,pp,cp,e,lm,pd,dv⟩ := hits i h
  refine ⟨p,pp,?_,m,e⟩
  by_contra! big
  obtain ⟨a,b,la,lp,up,cert⟩ := cover p big (by omega)
  have nd : ¬8 ∣ m := fun h => v (by rw [e]; exact dvd_mul_of_dvd_right h _)
  apply excludeInterval cert la lp up pp cp lm nd pd dv
  · rw [← e]; unfold top; omega
  · rw [← e]; omega
  · rw [← e]; exact found (by omega) (by omega) lo hi h16 good

open Cubic in
theorem cubic_of_assignments
    (none : ∀ n z : ℕ, ∀ g : ℕ → ℕ, Assignment n z g → False) : H4 := by
  intro n z hn hx lo hi hz hits
  have base : Necessary n z := by
    refine ⟨hn,by unfold top; omega,lo,hi,hz,?_⟩
    intro i h
    obtain ⟨p,m,d,_,_,_,_,pd,_,ed⟩ := hits i h
    exact ⟨d,pd,ed⟩
  have hb (y : ℕ) (s : site n z y) : ∃ p, Base y p := by
    obtain ⟨ly,uy,ne⟩ := s
    have nd : ¬8 ∣ y := by omega
    obtain ⟨p,m,d,pp,cp,e,lm,pd,dv,_⟩ := hits (y-n) (by omega)
    rw [Nat.add_sub_of_le ly] at e
    have hc : p^3 ∣ y := ⟨m,e⟩
    have hl : 3 ≤ p := by
      have := pp.two_le
      by_contra! lt
      rw [show p=2 by omega] at hc
      exact nd hc
    refine ⟨p,pp,hl,cp,hc,?_⟩
    intro huge
    have mu : m ≤ 9044 := by
      by_contra! h
      have : 1200001^3*9045 ≤ y := e.symm ▸ Nat.mul_le_mul (Nat.pow_le_pow_left huge 3) h
      omega
    have m8 : ¬8 ∣ m := fun hd => nd (e.symm ▸ dvd_mul_of_dvd_right hd _)
    exact ⟨m,MidCube.included lm mu m8 pd dv,e⟩
  choose! g hg using hb
  exact none n z g ⟨base,hg⟩

end A280074.Steps
