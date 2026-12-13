import FanCount
import FanTable3

namespace Fan.Count
open BatchCube Cubic

def quickBlock (depth u x mask : Nat) (ps : List Nat) : Bool :=
  Nat.beq (votes u x ps) 0 || block depth u x mask ps

def rounds (u D x mask : Nat) (ps : List Nat) (depth : Nat) : Nat → Bool
  | 0 => true
  | n+1 => quickBlock depth u (Nat.add x (Nat.mul (Nat.mul n D) u)) mask ps &&
    rounds u D x mask ps depth n

theorem progress {k i n z r m d D : ℕ} {f : ℕ → ℕ} {ps : List ℕ}
    (hi : i < k) (len : k ≤ 2^d) (h : ∀ t < k, f t ≤ C) (ok : r ≤ top)
    (lo : n ≤ r) (up : r ≤ n+7) (lz : n ≤ z) (uz : z ≤ n+7) (phase : z%16=8)
    (bounds : ∀ q ∈ ps, 3 ≤ q ∧ q ≤ 3000) (hit : found n z r i m ps)
    (lim : ps.length ≤ 512) (s : 4*b ≤ score (r+7) ps)
    (eq : f i = r%D)
    (test : rounds (unitVec k) D (vec k f) m ps d (top/D+1) = true) : reject n = true := by
  have step (a j : ℕ) (hj : j < a) (pass : rounds (unitVec k) D (vec k f) m ps d a = true) :
      quickBlock d (unitVec k) (vec k f + j*D*unitVec k) m ps = true := by
    induction a with
    | zero => omega
    | succ a ih =>
      rw [rounds,Bool.and_eq_true] at pass
      by_cases e : j=a
      · subst j; exact pass.1
      exact ih (by omega) pass.2
  have le : r/D ≤ top/D := Nat.div_le_div_right ok
  have pass := step _ (r/D) (by omega) test
  rw [broadcast,vec_add] at pass
  have rr : f i + r/D*D = r := by rw [eq,mul_comm,Nat.mod_add_div]
  let x j := f j + r/D*D
  have bound : ∀ t < k, x t ≤ C+top :=
    fun t ht => Nat.add_le_add (h t ht) ((Nat.div_mul_le_self r D).trans ok)
  have live := active hi bound (rr.trans_le ok) (fun p hp => (bounds _ hp).1) lim
    (by unfold x; rwa [rr])
  rw [quickBlock,Bool.or_eq_true,Nat.beq_eq] at pass
  exact block_ok hi len bound (rr.trans_le ok) (lo.trans_eq rr.symm)
    (rr.trans_le up) lz uz phase bounds (by unfold x; rwa [rr]) (pass.resolve_left live)

def sweep (D : ℕ) (ps rest : List ℕ) (bits : ℕ) (a : Plate) : Bool :=
  let u := unitVec a.width
  let x := residues u D (combine D a.cols ps bits)
  Nat.beq (existsSlot u x) 0 ||
    rounds u D x a.marks rest 11 (Nat.add (Nat.div top D) 1)

def trial (as : List Plate) (ps rest : List ℕ) (bits : ℕ) : Bool :=
  let D := Nat.pow ps.prod 3
  Nat.ble (Nat.add D 1) (2^107+1) && verify D ps bits && as.all (sweep D ps rest bits)

theorem swept {n z r bits : ℕ} {ps rest : List ℕ} {t : ℕ → ℕ} {a : Plate}
    (o : Observation n z r ps rest t) (length : rest.length ≤ 512)
    (s : 4*b ≤ score (r+7) rest) (fit : fits a (ps.map t))
    (hu : ps.prod^3 ≤ 2^107) (v : verify (ps.prod^3) ps bits = true)
    (pass : sweep (ps.prod^3) ps rest bits a = true) :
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
  unfold sweep at pass
  dsimp only at pass
  rw [ef,reduce_vec hd hu bound,Bool.or_eq_true,Nat.beq_eq] at pass
  apply progress hi (show a.width ≤ 2^11 from len) hg o.ok o.lo o.up o.lz o.uz
    o.phase o.bounds _ length s eg (pass.resolve_left nz)
  intro y hy uy ne
  rcases o.hits y hy uy ne with ⟨j,hj,e⟩|h
  · left
    rw [e]
    exact marks j hj
  exact Or.inr h

theorem trial_ok {n z r bits : ℕ} {ps rest : List ℕ} {t : ℕ → ℕ} {as : List Plate}
    (o : Observation n z r ps rest t) (length : rest.length ≤ 512)
    (s : 4*b ≤ score (r+7) rest) (planes : covered as ps.length)
    (pass : trial as ps rest bits = true) : reject n = true := by
  obtain ⟨a,ha,fit⟩ := planes _ (List.length_map ..) o.off o.zero o.span
  unfold trial at pass
  simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at pass
  have h : ps.prod^3+1 ≤ 2^107+1 := pass.1.1
  exact swept o length s fit (by omega) pass.1.2 (pass.2 a ha)

theorem triple {p q v data : ℕ} {rs : List ℕ} (bds : boundedRest rs)
    (lim : rs.length ≤ 512) (chk : trial list3 [p,q,v] rs data = true) :
    safe [p,q,v] rs := by
  intro bs sub n z y a
  obtain ⟨r,t,o⟩ := observe a (by simp) bds sub
  exact trial_ok o lim (four a rfl bds sub o.lo o.up) cover3 chk

end Fan.Count
