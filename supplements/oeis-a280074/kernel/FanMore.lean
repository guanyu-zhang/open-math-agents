import FanExtended

namespace Fan.Extended
open Cubic BatchCube

def run (D : ℕ) (ps rest : List ℕ) (bits : ℕ) (a : Plate) : Bool :=
  let u := unitVec a.width
  let x := residues u D (combine D a.cols ps bits)
  Nat.beq (existsSlot u x) 0 ||
    series u D x a.marks rest 0 (Nat.add (Nat.div top D) 1)

def test (as : List Plate) (ps rest : List ℕ) (bits : ℕ) : Bool :=
  let D := Nat.pow ps.prod 3
  Nat.ble (Nat.add D 1) (2^107+1) && verify D ps bits && as.all (run D ps rest bits)

theorem test_ok {as : List Plate} {ps rest : List ℕ} {bits : ℕ}
    (pass : test as ps rest bits = true) : Fan.test as ps rest bits = true := by
  simp only [test,Fan.test,Bool.and_eq_true,List.all_eq_true] at *
  refine ⟨pass.1,?_⟩
  intro a ha
  have h := pass.2 a ha
  simp only [run,Fan.run,Bool.or_eq_true] at h ⊢
  apply Or.imp_right _ h
  intro k
  rw [← series_group]
  exact series_ok k

def sweepRows (T : Tables) (ps : List ℕ) (d : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => true
  | _+1, [], _ => false
  | n+1, q::rs, data =>
    test (T d) (ps++[q]) (if Nat.beq d 7 then [] else rs) data &&
      sweepRows T ps d n rs (Nat.div data (Nat.pow 2 (64*d)))

theorem sweep_ok {T : Tables} {ps rs : List ℕ} {d n data : ℕ}
    (pass : sweepRows T ps d n rs data = true) : Fan.sweepRows T ps d n rs data = true := by
  induction n generalizing rs data with
  | zero => rfl
  | succ n ih =>
    cases rs with
    | nil => contradiction
    | cons q rs =>
      rw [sweepRows,Bool.and_eq_true] at pass
      rw [Fan.sweepRows,Bool.and_eq_true]
      exact ⟨test_ok pass.1,ih pass.2⟩

def inspect (T : Tables) (ps rs : List ℕ) (d : ℕ) : Work → Bool
  | .halt => Nat.ble (Nat.add d rs.length) 7
  | .many n data tail =>
    sweepRows T ps d n rs data && inspect T ps (rs.drop n) d tail
  | .step child tail =>
    match rs with
    | [] => false
    | q::qs => Nat.ble d 6 && inspect T (ps++[q]) qs (d+1) child && inspect T ps qs d tail

theorem inspect_ok {T : Tables} {ps rs : List ℕ} {d : ℕ} {w : Work}
    (h : inspect T ps rs d w = true) : Fan.inspect T ps rs d w = true := by
  induction w generalizing ps rs d with
  | halt => exact h
  | many n data tail ih =>
    rw [inspect,Bool.and_eq_true] at h
    rw [Fan.inspect,Bool.and_eq_true]
    exact ⟨sweep_ok h.1,ih h.2⟩
  | step child tail ih it =>
    cases rs with
    | nil => contradiction
    | cons q qs =>
      simp only [inspect,Fan.inspect,Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1,ih h.1.2⟩,it h.2⟩

def jobs (T : Tables) (q : ℕ) (rs : List ℕ) : List ℕ → List Work → Bool
  | [], [] => true
  | p::ps, w::ws => inspect T [p,q] rs 3 w && jobs T q rs ps ws
  | _, _ => false

theorem jobs_ok {q : ℕ} {ps : List ℕ} {ws : List Work}
    (h : jobs decks q (options q) ps ws = true) : Fan.jobs decks q (options q) ps ws = true := by
  induction ps generalizing ws with
  | nil => cases ws <;> exact h
  | cons p ps ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [jobs,Bool.and_eq_true] at h
      rw [Fan.jobs,Bool.and_eq_true]
      exact ⟨inspect_ok h.1,ih h.2⟩

theorem start {ps rs : List ℕ} {n : ℕ} (bd : boundedRest rs)
    (le : 2 ≤ ps.length) (u : ps.length ≤ 6) (data : ℕ)
    (h : sweepRows decks ps (ps.length+1) n rs data = true) :
    splitCases ps rs n := Fan.start bd le u data (sweep_ok h)

theorem nested {ps rs : List ℕ} (bd : boundedRest rs)
    (le : 2 ≤ ps.length) (u : ps.length ≤ 6) (w : Work)
    (h : inspect decks ps rs (ps.length+1) w = true) : safe ps rs :=
  Fan.nested bd le u w (inspect_ok h)

theorem section_ok {q l r : ℕ} (edge : r ≤ 3001 ∨ 3001 ≤ l)
    (ws : List Work) (h : jobs decks q (options q) (entries l r) ws = true) : area q l r :=
  Fan.section_ok assembled edge ws (jobs_ok h)

end Fan.Extended
