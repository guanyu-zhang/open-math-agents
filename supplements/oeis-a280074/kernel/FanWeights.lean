import FanMod
import Mathlib.Data.Nat.GCD.BigOperators

namespace Fan
open BatchCube

def weight (D p a : ℕ) := D / p^3 * (a % 2^64)

def value (D : ℕ) (h : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [],_ => 0
  | p::ps,a => weight D p a * h p + value D h ps (a / 2^64)

theorem check {D p a : ℕ} {ps : List ℕ} (v : verify D (p::ps) a = true) :
    weight D p a ≤ D ∧ weight D p a % p^3 = 1 ∧ verify D ps (a/2^64) = true := by
  rw [verify] at v
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at v
  refine ⟨?_,v.1.2,v.2⟩
  have h : a%2^64 + 1 ≤ p^3 := v.1.1
  exact (Nat.mul_le_mul_left (D/p^3) (by omega : a%2^64 ≤ p^3)).trans (Nat.div_mul_le_self _ _)

def columns (k i : ℕ) : List ℕ → List ℕ → Prop
  | [], [] => True
  | x::xs,j::js => (∃ f : ℕ → ℕ, x = vec k f ∧ (∀ l < k, f l ≤ 7) ∧ f i = j) ∧ columns k i xs js
  | _,_ => False

theorem weighted {D k i a : ℕ} {ps cs : List ℕ} {t : ℕ → ℕ}
    (c : columns k i cs (ps.map t)) (v : verify D ps a = true) :
    ∃ f : ℕ → ℕ, combine D cs ps a = vec k f ∧
      (∀ j < k, f j ≤ ps.length * (7*D)) ∧ f i = value D t ps a := by
  induction ps generalizing a cs with
  | nil =>
    refine ⟨fun _ => 0,?_,by simp,rfl⟩
    cases cs <;> simp [combine,vec_zero]
  | cons p ps ih =>
    cases cs with
    | nil => exact False.elim c
    | cons x xs =>
      obtain ⟨⟨g,he,hg,eg⟩,cc⟩ := (show (∃ f : ℕ → ℕ,
        x = vec k f ∧ (∀ l < k, f l ≤ 7) ∧ f i = t p) ∧ columns k i xs (ps.map t) from c)
      obtain ⟨hw,_,vv⟩ := check v
      obtain ⟨f,ef,hf,eq⟩ := ih cc vv
      refine ⟨fun j => g j * weight D p a + f j,?_,?_,?_⟩
      · change weight D p a * x + combine D xs ps (a/2^64) = _
        rw [he,mul_comm (weight _ _ _),ef,vec_mul,vec_add]
      · intro j hj
        rw [List.length_cons,add_mul,one_mul,add_comm (ps.length * _)]
        exact Nat.add_le_add (Nat.mul_le_mul (hg _ hj) hw) (hf _ hj)
      dsimp only
      rw [eg,eq,value,mul_comm (t p)]

theorem one_mod {D q a : ℕ} {ps : List ℕ} {t : ℕ → ℕ}
    (hq : q.Prime) (dq : q^3 ∣ D)
    (base : ∀ p ∈ ps, p.Prime ∧ p^3 ∣ D) (nd : ps.Nodup) (v : verify D ps a = true) :
    value D t ps a ≡ (if q ∈ ps then t q else 0) [MOD q^3] := by
  induction ps generalizing a with
  | nil => simp [value,Nat.ModEq]
  | cons p ps ih =>
    obtain ⟨_,e,vv⟩ := check v
    obtain ⟨pp,dp⟩ := base p (List.mem_cons_self ..)
    obtain ⟨np,nd'⟩ := List.nodup_cons.mp nd
    have tailEq := ih (fun r hr => base r (List.mem_cons_of_mem _ hr)) nd' vv
    rw [value]
    by_cases same : q=p
    · subst q
      rw [if_neg np] at tailEq
      have u : weight D p a ≡ 1 [MOD p^3] := by
        have : 1 < p^3 := Nat.one_lt_pow (by decide) pp.one_lt
        exact e.trans (Nat.mod_eq_of_lt this).symm
      simpa using (u.mul_right (t p)).add tailEq
    have co := ((Nat.coprime_primes hq pp).mpr same).pow_left 3 |>.pow_right 3
    have d : q^3 ∣ D/p^3 := co.dvd_of_dvd_mul_right (by rwa [Nat.div_mul_cancel dp])
    have z : weight D p a * t p ≡ 0 [MOD q^3] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _)
    simpa [same] using z.add tailEq

theorem combine_congr {x r : ℕ} {ps : List ℕ}
    (pr : ∀ p ∈ ps, p.Prime) (nd : ps.Nodup) (he : ∀ p ∈ ps, x ≡ r [MOD p^3]) :
    x ≡ r [MOD ps.prod^3] := by
  induction ps with
  | nil => simp [Nat.ModEq,Nat.mod_one]
  | cons p ps ih =>
    obtain ⟨np,nd'⟩ := List.nodup_cons.mp nd
    have pr' (q : ℕ) (hq : q ∈ ps) := pr q (List.mem_cons_of_mem p hq)
    have co : p.Coprime ps.prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes (pr p (List.mem_cons_self ..)) (pr' q hq)).mpr
        (fun eq => np (eq.symm ▸ hq))
    rw [List.prod_cons,mul_pow,← Nat.modEq_and_modEq_iff_modEq_mul ((co.pow_left 3).pow_right 3)]
    exact ⟨he _ (List.mem_cons_self ..),ih pr' nd' (fun q hq => he _ (List.mem_cons_of_mem _ hq))⟩

theorem value_mod {r a : ℕ} {ps : List ℕ} {t : ℕ → ℕ}
    (pr : ∀ p ∈ ps, p.Prime) (nd : ps.Nodup) (he : ∀ p ∈ ps, t p ≡ r [MOD p^3])
    (v : verify (ps.prod^3) ps a = true) :
    value (ps.prod^3) t ps a % (ps.prod^3) = r % (ps.prod^3) := by
  have dv (p : ℕ) (hp : p ∈ ps) : p^3 ∣ ps.prod^3 := by
    apply pow_dvd_pow_of_dvd
    obtain ⟨l,u,eq⟩ := List.append_of_mem hp
    rw [eq,List.prod_append,List.prod_cons]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  refine combine_congr pr nd (fun p hp => ?_)
  have m := one_mod (t:=t) (pr _ hp) (dv _ hp) (fun q hq => ⟨pr q hq,dv q hq⟩) nd v
  rw [if_pos hp] at m
  exact m.trans (he _ hp)

end Fan
