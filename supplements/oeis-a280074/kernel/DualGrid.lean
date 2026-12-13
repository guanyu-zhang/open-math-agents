import HighCheck
import NearSearch

namespace Dual
open BigPair BatchCube Cubic

def cap : Nat := 2^115

/-- Needed only for arguments below 2^67 and divisors below 2^35. -/
def modulo (u v Q : Nat) :=
  let f := Nat.add (Nat.div b Q) 1
  let z := Nat.mul (Nat.land (Nat.mul v f) (Nat.mul (Nat.sub b 1) u)) Q
  Nat.div (Nat.land z (Nat.mul (Nat.mul (Nat.sub cut 1) b) u)) b

def live (u x : Nat) :=
  Nat.land (Nat.sub (Nat.mul (Nat.add cap top) u) x) (Nat.mul cap u)

def tally (u x alive : Nat) (ps : List Nat) : Bool :=
  let y := Nat.land (Nat.add x (Nat.mul 7 u)) (Nat.mul (Nat.sub (2^76) 1) u)
  let bits := Nat.land (Near.votes u y ps) (Nat.mul 1024 alive)
  Near.review ps 13 bits y

def eachStep (u w : Nat) (ps : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, x =>
    let alive := live u x
    Nat.beq alive 0 || (tally u x alive ps && eachStep u w ps k (Nat.add w x))

def around (u z a Q w : Nat) (ps : List Nat) : Nat → Bool
  | 0 => true
  | j+1 =>
    let t := modulo u (Nat.mul a (j+1)) Q
    let x := product u z t
    eachStep u w ps 22 x && eachStep u w ps 22 (Nat.sub w x) && around u z a Q w ps j

def test (k z q bits : Nat) (ps : List Nat) : Bool :=
  let u := unitVec k
  let Q := Nat.pow q 3
  let low := Nat.mul (Nat.sub cut 1) u
  let a := Nat.land bits low
  let v := Nat.add (product u z a) (Nat.mul (Nat.sub Q 1) u)
  let w := Nat.mul (product u z u) Q
  Nat.ble k 8192 && Nat.beq v (Nat.mul (Nat.land (Nat.div v Q) low) Q) &&
    around u z a Q w ps 7

end Dual
