import ThreeSearch

namespace BatchCube

def stride : Nat := 2^192
def b : Nat := 2^112
def err : Nat := 2^80

def unitVec (k : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow stride k) 1) (Nat.sub stride 1)

def mark (u y q : Nat) : Nat :=
  let a := Nat.div b (Nat.pow q 3)
  let v := Nat.land (Nat.add (Nat.mul y a) (Nat.mul err u)) (Nat.mul (Nat.sub b 1) u)
  Nat.land (Nat.sub (Nat.mul (Nat.add (Nat.add b err) (Nat.mul 14 a)) u) v) (Nat.mul b u)

def total (u y : Nat) : List Nat → Nat
  | [] => 0
  | p::ps => Nat.add (mark u y p) (total u y ps)

def flags (u y : Nat) (ps : List Nat) : Nat :=
  Nat.land (Nat.add (Nat.mul (Nat.mul 507 b) u) (total u y ps)) (Nat.mul (Nat.mul 512 b) u)

/-- Ignore a block when it has no flags. Subdivide the rest to check
each flagged candidate by the full test. The last block may be padded. -/
def inspect : Nat → Nat → Nat → Bool
  | 0, v, y => Nat.beq v 0 || Cubic.localCheck true Cubic.small (Nat.mod y stride) 128
  | d+1, v, y =>
    Nat.beq v 0 ||
      let s := Nat.pow stride (Nat.pow 2 d)
      inspect d (Nat.mod v s) (Nat.mod y s) && inspect d (Nat.div v s) (Nat.div y s)

def check (k : Nat) (ps : List Nat) (z m : Nat) : Bool :=
  let u := unitVec k
  let y := Nat.add (Nat.mul z m) (Nat.mul 7 u)
  inspect 13 (flags u y ps) y

def encode : List Nat → Nat
  | [] => 0
  | p::ps => Nat.add (Nat.pow p 3) (Nat.mul stride (encode ps))

def rightMs (a : Nat) : List Nat :=
  MidCube.coeffs.filter fun m => Nat.ble (Nat.mul (Nat.pow a 3) m) Cubic.top

def sliceOK (a n k z : Nat) : Bool :=
  let ps := Cubic.giant a n
  Nat.ble k 8192 && Nat.beq ps.length k && Nat.beq (encode ps) z &&
    Nat.ble (a+n) (2*a) && Nat.ble 1200001 a

end BatchCube
