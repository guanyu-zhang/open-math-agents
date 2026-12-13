import DualComplete
import SecondCover

namespace Dual
open BatchCube BigPair Second Cubic

def baseTest (k z q bits : Nat) : Bool :=
  let u := unitVec k
  let Q := Nat.pow q 3
  let low := Nat.mul (Nat.sub cut 1) u
  let a := Nat.land bits low
  let v := Nat.add (product u z a) (Nat.mul (Nat.sub Q 1) u)
  Nat.ble k 8192 && Nat.beq v (Nat.mul (Nat.land (Nat.div v Q) low) Q)

def single (k z q bits j : Nat) : Bool :=
  let u := unitVec k
  let Q := Nat.pow q 3
  let a := Nat.land bits (Nat.mul (Nat.sub cut 1) u)
  let w := Nat.mul (product u z u) Q
  let t := modulo u (Nat.mul a j) Q
  let x := product u z t
  let ps := upTo q
  eachStep u w ps 22 x && eachStep u w ps 22 (Nat.sub w x)

def Ok (k z q : ℕ) := ∃ data, test k z q data (upTo q) = true

def RowProof (k z : ℕ) (qs : List ℕ) : Prop :=
  ∀ q ∈ qs, Ok k z q

theorem direct {k z q : ℕ} (data : ℕ) (t : test k z q data (upTo q) = true) :
    RowProof k z [q] := by
  intro v ht
  rw [List.mem_singleton] at ht
  subst v
  exact ⟨data,t⟩

theorem both {a b : Bool} (h : a = true ∧ b = true) : (a && b) = true := by
  rw [Bool.and_eq_true]
  exact h

theorem bySteps {k z q : ℕ} (data : ℕ) (base : baseTest k z q data = true)
    (s1 : single k z q data 1 = true) (s2 : single k z q data 2 = true)
    (s3 : single k z q data 3 = true) (s4 : single k z q data 4 = true)
    (s5 : single k z q data 5 = true) (s6 : single k z q data 6 = true)
    (s7 : single k z q data 7 = true) :
    RowProof k z [q] := by
  apply direct data
  apply both
  refine ⟨base,?_⟩
  exact both ⟨s7, both ⟨s6, both ⟨s5,
    both ⟨s4, both ⟨s3, both ⟨s2,
    both ⟨s1,rfl⟩⟩⟩⟩⟩⟩⟩

theorem mergeRows {k z : ℕ} {as bs : List ℕ}
    (x : RowProof k z as) (y : RowProof k z bs) : RowProof k z (as++bs) :=
  fun q h => (List.mem_append.mp h).elim (x q) (y q)

theorem panel {k z a n l r : ℕ} {qs : List ℕ}
    (pre : Prefix k a n z) (stop : a+n ≤ 1200001)
    (part : subset l r = qs) (pass : RowProof k z qs) : Rect a (a+n) l r := by
  obtain ⟨len,he⟩ := pre
  let ps := columns a n
  have eql : z = vec k (fetch ps) := by rw [← len,← he,encode_linear]
  have hlo (j : ℕ) (hj : j < k) : fetch ps j < 2^21 := by
    have hm : fetch ps j ∈ ps := fetch_mem (by change j < (columns a n).length; omega)
    obtain ⟨i,hi,ei⟩ := List.mem_range'.mp (List.mem_filter.mp hm).1
    omega
  intro p hp pl pu q hq ql qu _ wide
  have m : q ∈ subset l r := by
    rw [subset,odds_eq,List.mem_filter,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
    exact ⟨hq,ql,qu⟩
  rw [part] at m
  obtain ⟨val,proof⟩ := pass q m
  obtain ⟨i,hi,eq⟩ := fetch_index (cutout hp pl pu)
  have ind : i < k := by omega
  change fetch ps i = p at eq
  obtain ⟨j,hj,ej⟩ := List.mem_range'.mp (List.mem_filter.mp hq).1
  rw [eql] at proof
  rw [← eq] at wide ⊢
  apply passed hlo proof ind (by omega) (by omega) wide
  · intro v hv
    rw [upTo,odds_eq] at hv
    exact small_lo v (List.mem_filter.mp hv).1
  rw [upTo,odds_eq]
  exact (List.length_filter_le ..).trans (small_len.trans (by decide))

end Dual
