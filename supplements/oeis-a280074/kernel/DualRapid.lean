import DualRows
import SkipMore

namespace Dual.Rapid
open Cubic BigPair BatchCube Second

def final (u mask : Nat) : Bool :=
  let j := (u+8)%16
  Nat.beq j 15 ||
    let z := mask ||| (1 <<< j)
    let w := streak true z
    Nat.beq w 0 ||
      [0,1,2,3,4,5,6,7].all (fun k =>
        !w.testBit k || SkipD.extra (u-(k+7)) || reject (u-(k+7)))

theorem final_ok {u mask : ℕ} (pass : final u mask = true) : window true u mask = true := by
  simp only [final,window,Bool.or_eq_true,List.all_eq_true] at *
  refine Or.imp_right (Or.imp_right ?_) pass
  intro h i hi
  rcases h i hi with (v|v)|v
  · exact .inl v
  · exact .inr (SkipD.extra_ok v)
  · exact .inr v

def review (ps : List Nat) : Nat → Nat → Nat → Bool
  | 0, v, y => Nat.beq v 0 || final (Nat.mod y stride) (paint ps (Nat.mod y stride) 128)
  | d+1, v, y =>
    Nat.beq v 0 ||
      let s := Nat.pow stride (Nat.pow 2 d)
      review ps d (Nat.mod v s) (Nat.mod y s) && review ps d (Nat.div v s) (Nat.div y s)

theorem review_ok {d v y : ℕ} {ps : List Nat} (pass : review ps d v y = true) :
    Near.review ps d v y = true := by
  induction d generalizing v y with
  | zero =>
    rw [review,Bool.or_eq_true] at pass
    rw [Near.review,Bool.or_eq_true]
    exact Or.imp_right final_ok pass
  | succ d ih =>
    rw [review,Bool.or_eq_true] at pass
    rw [Near.review,Bool.or_eq_true]
    apply Or.imp_right _ pass
    dsimp only
    rw [Bool.and_eq_true,Bool.and_eq_true]
    exact fun h => ⟨ih h.1,ih h.2⟩

def tally (u x alive : Nat) (ps : List Nat) : Bool :=
  let y := Nat.land (Nat.add x (Nat.mul 7 u)) (Nat.mul (Nat.sub (2^76) 1) u)
  let bits := Nat.land (Near.votes u y ps) (Nat.mul 1024 alive)
  review ps 13 bits y

def eachStep (u w : Nat) (ps : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, x =>
    let alive := live u x
    Nat.beq alive 0 || (tally u x alive ps && eachStep u w ps k (Nat.add w x))

theorem each_ok {u w k x : ℕ} {ps : List Nat} (pass : eachStep u w ps k x = true) :
    Dual.eachStep u w ps k x = true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [eachStep,Dual.eachStep,Bool.or_eq_true,Bool.and_eq_true,tally,Dual.tally] at pass ⊢
    exact Or.imp_right (fun h => ⟨review_ok h.1,ih h.2⟩) pass

def single (k z q bits j : Nat) : Bool :=
  let u := unitVec k
  let Q := Nat.pow q 3
  let a := Nat.land bits (Nat.mul (Nat.sub cut 1) u)
  let w := Nat.mul (product u z u) Q
  let t := modulo u (Nat.mul a j) Q
  let x := product u z t
  let ps := upTo q
  eachStep u w ps 22 x && eachStep u w ps 22 (Nat.sub w x)

theorem single_ok {k z q bits j : ℕ} (h : single k z q bits j = true) :
    Dual.single k z q bits j = true := by
  simp only [single,Dual.single,Bool.and_eq_true] at h ⊢
  exact ⟨each_ok h.1,each_ok h.2⟩

theorem bySteps {k z q : ℕ} (data : ℕ) (base : baseTest k z q data = true)
    (s1 : single k z q data 1 = true) (s2 : single k z q data 2 = true)
    (s3 : single k z q data 3 = true) (s4 : single k z q data 4 = true)
    (s5 : single k z q data 5 = true) (s6 : single k z q data 6 = true)
    (s7 : single k z q data 7 = true) :
    RowProof k z [q] :=
  Dual.bySteps data base (single_ok s1) (single_ok s2) (single_ok s3)
    (single_ok s4) (single_ok s5) (single_ok s6) (single_ok s7)

def all (k z q b : Nat) :=
  baseTest k z q b && single k z q b 1 && single k z q b 2 &&
  single k z q b 3 && single k z q b 4 && single k z q b 5 &&
  single k z q b 6 && single k z q b 7

theorem direct {k z q : ℕ} (data : ℕ) (h : all k z q data = true) : RowProof k z [q] := by
  simp only [all,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨b,s1⟩,s2⟩,s3⟩,s4⟩,s5⟩,s6⟩,s7⟩ := h
  exact bySteps data b s1 s2 s3 s4 s5 s6 s7

end Dual.Rapid
