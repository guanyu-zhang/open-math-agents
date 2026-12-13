import CubicRun
import ThreeTable

namespace Cubic

def separate : List ℕ := [401,109,43,19]

def scheduled (xs : List ℕ) (f : ℕ → Bool) : Bool :=
  (List.range 32).all (fun i => (lane i 32 xs).all f)

def shortJobs : Bool :=
  separate.all low && scheduled ((small ++ medium).filter (fun p => !separate.contains p)) low

def pairJobs : Bool := scheduled medium.reverse (large medium)

def longJobs : Bool :=
  (List.range 32).all (fun j =>
    (giant (1200001 + 9720852*j/32) (9720852*(j+1)/32 - 9720852*j/32)).all huge)

theorem combine {xs : List ℕ} {f : ℕ → Bool} (h : scheduled xs f = true) :
    xs.all f = true := by
  rw [List.all_eq_true]
  intro p hp
  have hm : p ∈ xs.zipIdx.map Prod.fst := by rwa [List.zipIdx_map_fst]
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hm
  have hi := List.all_eq_true.mp h (v.2%32) (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp hi p (List.mem_map.mpr
    ⟨v,List.mem_filter.mpr ⟨hv,by simp⟩,eq⟩)

theorem short_all (h : shortJobs = true) : (small ++ medium).all low = true := by
  rw [shortJobs,Bool.and_eq_true] at h
  rw [List.all_eq_true]
  intro p hp
  by_cases hs : p ∈ separate
  · exact List.all_eq_true.mp h.1 _ hs
  exact List.all_eq_true.mp (combine h.2) p (List.mem_filter.mpr
    ⟨hp,by simp [hs]⟩)

theorem pair_all (h : pairJobs = true) : medium.all (large medium) = true := by
  rw [List.all_eq_true]
  intro p hp
  exact List.all_eq_true.mp (combine h) p (List.mem_reverse.mpr hp)

theorem long_all (h : longJobs = true) : giants.all huge = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨mem,good⟩ := List.mem_filter.mp hp
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp mem
  let j := (32*(i+1)-1)/9720852
  have hj : j < 32 := by unfold j; omega
  have l : 9720852*j/32 ≤ i := by unfold j; omega
  have u : i < 9720852*(j+1)/32 := by unfold j; omega
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  apply List.all_eq_true.mp hj' p
  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨i-9720852*j/32,by omega,by omega⟩,good⟩

end Cubic
