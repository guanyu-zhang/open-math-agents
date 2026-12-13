import FanTrack

namespace Fan
open Cubic

abbrev Tables := ℕ → List Plate

def ready (T : Tables) := ∀ d, 3 ≤ d → d ≤ 7 → covered (T d) d

def boundedRest (rs : List ℕ) := ∀ q ∈ rs, 3 ≤ q ∧ q ≤ 3000

theorem enough {ps rs : List ℕ} (lt : ps.length+rs.length < 7) : safe ps rs := by
  intro bs sub n z y a
  have := sub.length_le
  have h := a.len
  rw [List.length_append] at h
  omega

theorem stitch {ps rs : List ℕ} {q : ℕ}
    (head : safe (ps++[q]) rs) (rest : safe ps rs) : safe ps (q::rs) := by
  intro bs sub
  rcases List.sublist_cons_iff.mp sub with rem|⟨s,rfl,h⟩
  · exact rest _ rem
  intro n z y a
  apply head s h n z y
  simpa using a

theorem widen {ps rs : List ℕ} (l : ps.length = 7) (h : safe ps []) : safe ps rs := by
  intro bs _ n z y a
  have ha := a.len
  rw [List.length_append,l] at ha
  have e : bs = [] := List.length_eq_zero_iff.mp (by omega)
  subst bs
  exact h _ .slnil n z y a

/-- One word of data per tentative base, six or fewer additional words
per completed tuple. The upper words belong to the following tuples. -/
def sweepRows (T : Tables) (ps : List ℕ) (d : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => true
  | _+1, [], _ => false
  | n+1, q::rs, data =>
    test (T d) (ps++[q]) (if Nat.beq d 7 then [] else rs) data &&
      sweepRows T ps d n rs (Nat.div data (Nat.pow 2 (64*d)))

theorem sweep_ok {T : Tables} (ht : ready T) {ps rs : List ℕ} {d n data : ℕ}
    (ed : ps.length+1=d) (l : 3 ≤ d) (u : d ≤ 7) (b : boundedRest rs)
    (h : sweepRows T ps d n rs data = true)
    (tail : safe ps (rs.drop n)) : safe ps rs := by
  induction n generalizing rs data with
  | zero => exact tail
  | succ n ih =>
    cases rs with
    | nil => simp [sweepRows] at h
    | cons q rs =>
      rw [sweepRows,Bool.and_eq_true] at h
      have b' : boundedRest rs := fun r hr => b r (List.mem_cons_of_mem _ hr)
      refine stitch ?_ (ih b' h.2 tail)
      have ln : (ps++[q]).length=d := by simp [ed]
      have ne : ps++[q] ≠ [] := by simp
      have cov : covered (T d) (ps++[q]).length := by rw [ln]; exact ht d l u
      have t := h.1
      split at t
      · rename_i eq
        rw [Nat.beq_eq] at eq
        exact widen (ln.trans eq) (sealed_rows ne (by simp) cov t)
      exact sealed_rows ne b' cov t

/-- Recursion instructions. Their only purpose is to choose when to
group columns and where to start a new calculation. -/
inductive Work where
  | halt
  | many (n data : ℕ) (tail : Work)
  | step (child tail : Work)

def inspect (T : Tables) (ps rs : List ℕ) (d : ℕ) : Work → Bool
  | .halt => Nat.ble (Nat.add d rs.length) 7
  | .many n data tail =>
    sweepRows T ps d n rs data && inspect T ps (rs.drop n) d tail
  | .step child tail =>
    match rs with
    | [] => false
    | q::qs => Nat.ble d 6 && inspect T (ps++[q]) qs (d+1) child && inspect T ps qs d tail

theorem inspect_ok {T : Tables} (ht : ready T) {ps rs : List ℕ} {d : ℕ} {w : Work}
    (ed : ps.length+1=d) (l : 3 ≤ d) (u : d ≤ 7) (b : boundedRest rs)
    (h : inspect T ps rs d w = true) : safe ps rs := by
  induction w generalizing ps rs d with
  | halt =>
    rw [inspect,Nat.ble_eq] at h
    change d + rs.length ≤ 7 at h
    exact enough (by omega)
  | many n data tail ih =>
    rw [inspect,Bool.and_eq_true] at h
    exact sweep_ok ht ed l u b h.1
      (ih ed l u (fun _ hr => b _ (List.mem_of_mem_drop hr)) h.2)
  | step child tail ih it =>
    cases rs with
    | nil => simp [inspect] at h
    | cons q qs =>
      rw [inspect] at h
      simp only [Bool.and_eq_true,Nat.ble_eq] at h
      have b' : boundedRest qs := fun r hr => b r (List.mem_cons_of_mem _ hr)
      exact stitch
        (ih (by simp [ed]) (by omega) (by omega) b' h.1.2) (it ed l u b' h.2)

end Fan
