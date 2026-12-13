import FanPlate

namespace Fan
open BatchCube

def dots : List ℕ → ℕ
  | [] => 0
  | x::xs => Nat.lor (dots xs) (Nat.pow 2 (7 + Nat.mod x 8))

def col (js : List ℕ) := Nat.mod (js.headD 0) 8

def transpose : ℕ → List (List ℕ) → List ℕ
  | 0, _ => []
  | d+1, rs => Near.encode (rs.map col) :: transpose d (rs.map List.tail)

def make (d : ℕ) (rs : List (List ℕ)) : Plate :=
  ⟨rs.length,transpose d rs,Near.encode (rs.map dots)⟩

theorem dots_size (js : List ℕ) : dots js < stride := by
  induction js with
  | nil => decide
  | cons x xs ih =>
    change (dots xs ||| 2^(7+x%8)) < 2^192
    exact Nat.or_lt_two_pow ih (Nat.pow_lt_pow_right (by decide) (by omega))

theorem dots_hit {js : List ℕ} {j : ℕ} (hj : j ∈ js) (le : j < 8) :
    (dots js).testBit (7+j) = true := by
  induction js with
  | nil => contradiction
  | cons x xs ih =>
    change (dots xs ||| 2^(7+x%8)).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hj with rfl|m
    · exact Or.inr (by rw [Nat.mod_eq_of_lt le,Nat.testBit_two_pow_self])
    exact Or.inl (ih m)

theorem packed_eq (rs : List (List ℕ)) (f : List ℕ → ℕ) :
    Near.encode (rs.map f) = vec rs.length (fetch (rs.map f)) := by
  rw [Near.linear_eq,List.length_map]

theorem mapped {rs : List (List ℕ)} {i : ℕ} (hi : i < rs.length) (f : List ℕ → ℕ) :
    fetch (rs.map f) i = f rs[i] := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons j js ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.map_cons,fetch,List.getElem_cons_succ]
      exact ih (by simpa using hi)

theorem linked {rs : List (List ℕ)} {i d : ℕ} (hi : i < rs.length) {js : List ℕ}
    (e : rs[i] = js) (l : js.length=d) (sm : ∀ j ∈ js, j < 8) :
    columns rs.length i (transpose d rs) js := by
  induction d generalizing rs js with
  | zero =>
    rw [List.length_eq_zero_iff.mp l,transpose,columns]
    trivial
  | succ d ih =>
    cases js with
    | nil => simp at l
    | cons j js =>
      have h := sm j (List.mem_cons_self ..)
      rw [transpose,columns]
      constructor
      · refine ⟨_,packed_eq rs col,?_,?_⟩
        · intro u hu
          rw [mapped hu]
          exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 8))
        rw [mapped hi,e]
        exact Nat.mod_eq_of_lt h
      have hi' : i < (rs.map List.tail).length := by simpa using hi
      have eq : (rs.map List.tail)[i] = js := by rw [List.getElem_map,e]; rfl
      have hh := ih hi' eq (by simpa using l) (fun x hx => sm x (List.mem_cons_of_mem _ hx))
      rwa [List.length_map] at hh

theorem fit_table {rs : List (List ℕ)} {d : ℕ} {js : List ℕ} (h : js ∈ rs)
    (len : rs.length ≤ 2048) (l : js.length=d) (sm : ∀ j ∈ js, j < 8) :
    fits (make d rs) js := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  refine ⟨i,hi,len,linked hi e l sm,?_⟩
  have bd : bounded rs.length (fetch (rs.map dots)) := by
    intro u hu
    rw [mapped hu]
    exact dots_size _
  intro j hj
  have le := sm _ hj
  change (Near.encode (rs.map dots)).testBit _ = true
  rw [packed_eq,← location _ _ (by omega : 7+j < 192),vec_digit bd hi,mapped hi,e]
  exact dots_hit hj le

/-- Complete a prefix using fresh offsets, one at a time. -/
def extend : ℕ → List ℕ → List (List ℕ)
  | 0, xs => [xs]
  | d+1, xs => (List.range 8).flatMap fun j =>
    if xs.contains j then [] else extend d (xs++[j])

def layout (d k : ℕ) : List Plate :=
  (extend k []).map fun xs =>
    make d ((extend (d-k) xs).filter (fun js => js.contains 0))

theorem extended {xs ys : List ℕ} (nd : (xs++ys).Nodup)
    (sm : ∀ j ∈ xs++ys, j < 8) : xs++ys ∈ extend ys.length xs := by
  induction ys generalizing xs with
  | nil => simp [extend]
  | cons j js ih =>
    rw [List.length_cons,extend,List.mem_flatMap]
    have nj : j ∉ xs := fun mem => (List.nodup_append.mp nd).2.2 j mem j (List.mem_cons_self ..) rfl
    refine ⟨j,List.mem_range.mpr (sm j (by simp)),?_⟩
    rw [if_neg (by simpa using nj : ¬xs.contains j = true)]
    simpa using ih (xs:=xs++[j]) (by simpa using nd) (by simpa using sm)

theorem layout_ok {as : List Plate} {d k : ℕ} (hk : k ≤ d)
    (eq : as = layout d k) (ok : as.all (fun a => Nat.ble a.width 2048) = true) :
    covered as d := by
  subst as
  intro js len nd z sm
  have a : js.take k ∈ extend k [] := by
    have ex := extended (xs:=[]) (ys:=js.take k) (by rw [List.nil_append]; exact nd.take)
      (by simpa using (fun j (h : j ∈ js.take k) => sm j (List.mem_of_mem_take h)))
    simpa [List.length_take,len,min_eq_left hk] using ex
  have b : js ∈ extend (d-k) (js.take k) := by
    have ex := extended (xs:=js.take k) (ys:=js.drop k)
      (by simpa using nd) (by simpa using sm)
    simpa [List.length_drop,len] using ex
  let rs := (extend (d-k) (js.take k)).filter (fun js => js.contains 0)
  have mem : make d rs ∈ layout d k := List.mem_map.mpr ⟨_,a,rfl⟩
  have small := Nat.ble_eq.mp (List.all_eq_true.mp ok _ mem)
  exact ⟨_,mem,fit_table (List.mem_filter.mpr ⟨b,List.contains_iff_mem.mpr z⟩) small len sm⟩

end Fan
