module
public import HighCheck

@[expose] public section
namespace BigPair

def columns (l w : Nat) : List Nat := (List.range' l w).filter
  (fun p => Nat.beq (Nat.gcd p (List.range' 1 1100).prod) 1)

def exceptional (rows : List Row) := rows.filter (fun t => !(t.2.isEmpty))

def Sheet (k h z l w : Nat) (exceptions : List Row) : Prop :=
  ∃ rows, complete k h z rows ∧ rows.map Prod.fst = columns l w ∧ exceptional rows = exceptions

def encode : List Nat → Nat
  | [] => 0
  | a::as => Nat.add a (Nat.mul radix (encode as))

def Prefix (k h w z : Nat) : Prop :=
  let ps := columns h w
  ps.length = k ∧ encode ps = z

end BigPair
