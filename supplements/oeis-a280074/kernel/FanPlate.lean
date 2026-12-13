import FanWeights
import FanBlock

namespace Fan
open BatchCube Cubic

structure Plate where
  width : ℕ
  cols : List ℕ
  marks : ℕ

def fits (a : Plate) (js : List ℕ) : Prop :=
  ∃ i < a.width, a.width ≤ 2048 ∧ columns a.width i a.cols js ∧
    ∀ j ∈ js, a.marks.testBit (7+j+192*i) = true

def covered (as : List Plate) (d : ℕ) : Prop :=
  ∀ js : List ℕ, js.length = d → js.Nodup → 0 ∈ js → (∀ j ∈ js, j < 8) →
    ∃ a ∈ as, fits a js

def run (D : ℕ) (ps rest : List ℕ) (bits : ℕ) (a : Plate) : Bool :=
  let u := unitVec a.width
  let x := residues u D (combine D a.cols ps bits)
  Nat.beq (existsSlot u x) 0 ||
    group u D x a.marks rest 11 (Nat.add (Nat.div top D) 1)

def test (as : List Plate) (ps rest : List ℕ) (bits : ℕ) : Bool :=
  let D := Nat.pow ps.prod 3
  Nat.ble (Nat.add D 1) (2^107+1) && verify D ps bits && as.all (run D ps rest bits)

structure Observation (n z r : ℕ) (ps rest : List ℕ) (t : ℕ → ℕ) : Prop where
  pr : ∀ p ∈ ps, p.Prime
  uniq : ps.Nodup
  len : ps.length ≤ 7
  pass : ∀ p ∈ ps, t p ≡ r [MOD p^3]
  span : ∀ j ∈ ps.map t, j < 8
  off : (ps.map t).Nodup
  zero : 0 ∈ ps.map t
  lo : n ≤ r
  up : r ≤ n+7
  lz : n ≤ z
  uz : z ≤ n+7
  phase : z%16=8
  ok : r ≤ top
  bounds : ∀ q ∈ rest, 3 ≤ q ∧ q ≤ 3000
  hits : ∀ y, n ≤ y → y ≤ n+7 → y ≠ z →
    (∃ j ∈ ps.map t, r+7-y=7+j) ∨ ∃ q ∈ rest, q^3 ∣ y

theorem run_ok {n z r bits : ℕ} {ps rest : List ℕ} {t : ℕ → ℕ} {a : Plate}
    (o : Observation n z r ps rest t) (fit : fits a (ps.map t))
    (hu : ps.prod^3 ≤ 2^107) (v : verify (ps.prod^3) ps bits = true)
    (pass : run (ps.prod^3) ps rest bits a = true) :
    reject n = true := by
  obtain ⟨i,hi,len,col,marks⟩ := fit
  obtain ⟨f,ef,hf,eq⟩ := weighted col v
  let D := ps.prod^3
  have hd : 0 < D := by
    apply pow_pos
    suffices ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → 0 < l.prod from this ps o.pr
    intro l hl
    induction l with
    | nil => decide
    | cons p ps ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (hl _ (List.mem_cons_self ..)).pos
        (ih (fun h hm => hl _ (List.mem_cons_of_mem p hm)))
  have bound (j : ℕ) (hj : j < a.width) : f j ≤ 64*D := by
    have lt := (hf _ hj).trans (Nat.mul_le_mul_right (7*D) o.len)
    change f j ≤ 7*(7*D) at lt
    omega
  have ev : f i%D = r%D := by rw [eq]; exact value_mod o.pr o.uniq o.pass v
  let g j := decode D (f j)
  have eg : g i = r%D :=
    (exact_residue hd hu (bound i hi) (ev.trans_le ((Nat.mod_le _ _).trans o.ok))).trans ev
  have hg : ∀ j < a.width, g j ≤ C := fun j _ => (Nat.mod_lt _ (by decide : 0 < C)).le
  have nz : existsSlot (unitVec a.width) (vec a.width g) ≠ 0 := by
    change Dual.live _ _ ≠ 0
    intro e
    have h := Dual.active_slot (f:=g) (fun j hj => (hg j hj).trans (Nat.le_add_right _ top))
      hi (eg.trans_le ((Nat.mod_le _ _).trans o.ok))
    simp [e,digit,Dual.cap] at h
  unfold run at pass
  dsimp only at pass
  rw [ef,reduce_vec hd hu bound,Bool.or_eq_true,Nat.beq_eq] at pass
  apply group_ok hi (show a.width ≤ 2^11 from len) hg o.ok o.lo o.up o.lz o.uz
    o.phase o.bounds _ eg (pass.resolve_left nz)
  intro y hy uy ne
  rcases o.hits y hy uy ne with ⟨j,hj,e⟩|h
  · left
    rw [e]
    exact marks j hj
  exact Or.inr h

theorem test_ok {n z r bits : ℕ} {ps rest : List ℕ} {t : ℕ → ℕ} {as : List Plate}
    (o : Observation n z r ps rest t) (planes : covered as ps.length)
    (pass : test as ps rest bits = true) : reject n = true := by
  obtain ⟨a,ha,fit⟩ := planes _ (List.length_map ..) o.off o.zero o.span
  unfold test at pass
  simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at pass
  have h : ps.prod^3+1 ≤ 2^107+1 := pass.1.1
  exact run_ok o fit (by omega) pass.1.2 (pass.2 a ha)

end Fan
