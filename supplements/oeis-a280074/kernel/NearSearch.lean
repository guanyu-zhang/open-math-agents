import VectorCheck

namespace Near
open BatchCube Cubic

/-- With this many smaller bases, a fifth hit is still necessary. -/
def votes (u y : Nat) (ps : List Nat) :=
  Nat.land (Nat.add (Nat.mul (Nat.mul 8187 b) u) (total u y ps)) (Nat.mul (Nat.mul 8192 b) u)

def review (ps : List Nat) : Nat → Nat → Nat → Bool
  | 0, v, y => Nat.beq v 0 || localCheck true ps (Nat.mod y stride) 128
  | d+1, v, y =>
    Nat.beq v 0 ||
      let s := Nat.pow stride (Nat.pow 2 d)
      review ps d (Nat.mod v s) (Nat.mod y s) && review ps d (Nat.div v s) (Nat.div y s)

def encode : List Nat → Nat
  | [] => 0
  | y::ys => Nat.add y (Nat.mul stride (encode ys))

def single (ps ys : List Nat) : Bool :=
  let k := ys.length
  let y := encode ys
  Nat.ble k 8192 && review ps 13 (votes (unitVec k) y ps) y

def allBatches (ps : List Nat) : Nat → List Nat → Bool
  | 0, ys => ys.isEmpty
  | k+1, ys =>
    ys.isEmpty || (single ps (ys.take 1024) && allBatches ps k (ys.drop 1024))

def progress (s : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, ys => ys
  | k+1, x, ys =>
    if Nat.ble x top then progress s k (Nat.add x s) (Nat.add x 7::ys)
    else ys

/-- At most 22 multiples per residue class since both bases exceed 3000. -/
def addOne (P Q lim k : Nat) (ys : List Nat) :=
  if Nat.ble k lim then progress (Nat.mul P Q) 22 (Nat.mul P k) ys else ys

def addAll (P Q lim a : Nat) : Nat → List Nat → List Nat
  | 0, ys => ys
  | d+1, ys =>
    let k := Nat.mod (Nat.mul a (d+1)) Q
    addAll P Q lim a d (addOne P Q lim k (addOne P Q lim (Nat.mod (Nat.sub Q k) Q) ys))

def addresses (q Q : Nat) : List Nat → Nat → List Nat → Option (List Nat)
  | [], _, ys => some ys
  | p::ps, data, ys =>
    let tail := Nat.div data 18446744073709551616
    if Nat.ble p q then addresses q Q ps tail ys else
    let P := Nat.pow p 3
    let a := Nat.mod data 18446744073709551616
    if Nat.beq (Nat.mod (Nat.mul P a) Q) 1 then
      let lim := Nat.div top P
      let f := Nat.mod (Nat.mul a 420) Q
      let w := Nat.add (Nat.mul 420 lim) 1
      if Nat.ble w f && Nat.ble (Nat.add f w) Q then addresses q Q ps tail ys else
      addresses q Q ps tail (addAll P Q lim a 7 ys)
    else none

def run (smaller ps : List Nat) (q code : Nat) : Bool :=
  match addresses q (Nat.pow q 3) ps code [] with
  | none => false
  | some ys => allBatches smaller 256 ys

end Near
