import HighResult
import HighSummary
import VectorProof
import ShortColumns

namespace BigPair
open BatchCube Cubic


def validPair (p q : ℕ) : Prop :=
  (∃ a, p^3*a%q^3=1 ∧ interior (q^3) a (top/p^3)) ∨
  double (p^3) (top/p^3) q (below q) = true

def allowed (z : ℕ) (t : Row) : Bool :=
  t.2.all fun i =>
    let p := Nat.mod (Nat.div z (Nat.pow radix i)) radix
    Nat.ble p t.1 || double (p^3) (top/p^3) t.1 (below t.1)

def Area (a b l r : ℕ) : Prop :=
  ∀ p ∈ medium, a ≤ p → p < b → ∀ q ∈ medium, l ≤ q → q < r → q < p → validPair p q

theorem cutout {p a w : ℕ} (mem : p ∈ medium) (l : a ≤ p) (u : p < a+w) : p ∈ columns a w :=
  List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-a,by omega,by omega⟩,(List.mem_filter.mp mem).2⟩

theorem encode_linear (ps : List ℕ) : encode ps = vec ps.length (fetch ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p + stride * encode ps = vec (ps.length+1) _
    rw [ih, vec]
    rfl

theorem area {k h z l w n : ℕ} {es : List Row} (pos : 1 ≤ h) (bound : h+n ≤ 1200001)
    (pre : Prefix k h n z) (cert : Sheet k h z l w es)
    (pass : es.all (allowed z) = true) : Area h (h+n) l (l+w) := by
  obtain ⟨len,he⟩ := pre
  let ps := columns h n
  have eql : z = vec k (fetch ps) := by
    rw [← len,← he,encode_linear]
  have range (j : ℕ) (hj : j < k) : h ≤ fetch ps j ∧ fetch ps j < h+n := by
    have hm : fetch ps j ∈ ps := fetch_mem (by change j < (columns h n).length; omega)
    obtain ⟨i,hi,ei⟩ := List.mem_range'.mp (List.mem_filter.mp hm).1
    omega
  have hlo (j : ℕ) (hj : j < k) : fetch ps j < 2^21 := by have := range j hj; omega
  have bd : bounded k (fetch ps) := fun j hj => (hlo j hj).trans (by decide : 2^21 < stride)
  intro p hp pl pu q hq ql qu lt
  obtain ⟨i,hi,eq⟩ := fetch_index (cutout hp pl pu)
  have index : i < k := by omega
  have dig : digit z i = p := by rw [eql,vec_digit bd index]; exact eq
  obtain ⟨rows,ok,keys,rest⟩ := cert
  have qm := cutout hq ql qu
  rw [← keys] at qm
  obtain ⟨⟨q',js⟩,hm,eq'⟩ := List.mem_map.mp qm
  change q'=q at eq'
  subst q'
  by_cases skip : i ∈ js
  · have mm : (q,js) ∈ es := by
      rw [← rest]
      apply List.mem_filter.mpr
      exact ⟨hm,by cases js <;> simp_all only [List.not_mem_nil,
        List.isEmpty_cons,Bool.not_false]⟩
    have good := List.all_eq_true.mp (List.all_eq_true.mp pass _ mm) i skip
    change (Nat.ble (digit z i) q ||
      double ((digit z i)^3) (top/(digit z i)^3) q (below q)) = true at good
    rw [dig,Bool.or_eq_true,Nat.ble_eq] at good
    exact Or.inr (good.resolve_left (by omega))
  have hiq : q^3 < cut := by
    obtain ⟨j,hj,ej⟩ := List.mem_range'.mp (List.mem_filter.mp hq).1
    exact (Nat.pow_le_pow_left (by omega : q ≤ 1200000) 3).trans_lt (by decide)
  have loq : 1 < q^3 := by
    obtain ⟨j,hj,ej⟩ := List.mem_range'.mp (List.mem_filter.mp hq).1
    exact lt_of_lt_of_le (by decide : 1 < 3^3) (Nat.pow_le_pow_left (by omega : 3 ≤ q) 3)
  have hy : top/p^3 ≤ top/h^3 :=
    Nat.div_le_div_left (Nat.pow_le_pow_left pl 3) (pow_pos pos _)
  have key := ok _ hm
  rw [eql] at key
  have truth := valid_at key hlo loq hiq index skip (lim:=top/p^3)
  change fetch ps i = p at eq
  rw [eq] at truth
  exact Or.inl (truth hy)

theorem horizontal {a b c d e : ℕ} (x : Area a b c d) (y : Area a b d e) : Area a b c e := by
  intro p hp pl pu q hq ql qu lt
  rcases lt_or_ge q d with h|h
  · exact x p hp pl pu q hq ql h lt
  exact y p hp pl pu q hq h qu lt

theorem hold {z : ℕ} {xs ys : List Row} (a : xs.all (allowed z) = true)
    (b : ys.all (allowed z) = true) : (xs ++ ys).all (allowed z) = true := by
  rw [List.all_append,a,b]
  rfl

end BigPair
