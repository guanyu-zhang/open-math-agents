import FourSearch

namespace PowerFour

def cell (p q : Nat) : Bool := Nat.beq p q || pair p q
def slab (ps qs : List Nat) : Bool :=
  ps.all (fun p => qs.all (cell p))

def offset (p q d : Nat) : Bool :=
  let P := Nat.pow p 4
  let Q := Nat.pow q 4
  let y := Q*(inv p q*d%P)
  !Nat.ble y top || branch p q y (P*Q)

theorem offset_complete {p q : Nat} (hi : Nat.beq (Nat.mod (Nat.mul (Nat.pow q 4) (inv p q)) (Nat.pow p 4)) 1 = true)
    (hk : [1,2,3,4,5,6,7].all (offset p q) = true) : slab [p] [q] = true := by
  unfold offset at hk
  unfold slab
  simp only [List.all_cons, List.all_nil, Bool.and_true, cell, pair, hi, Bool.true_and]
  simp only [List.all_cons, List.all_nil, Bool.and_true] at hk
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  exact Or.inr hk

theorem glueX {a b c : List Nat} (x : slab a c = true) (y : slab b c = true) :
    slab (a ++ b) c = true := by
  unfold slab at *
  rw [List.all_append,x,y]
  rfl

theorem glueY {a b c : List Nat} (x : slab a b = true) (y : slab a c = true) :
    slab a (b ++ c) = true := by
  unfold slab at *
  rw [List.all_eq_true] at *
  intro p hp
  rw [List.all_append,x p hp,y p hp]
  rfl

end PowerFour
