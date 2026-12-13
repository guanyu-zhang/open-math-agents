import VectorCheck

namespace Fan
open Cubic BatchCube

/-- Powers of two used for simultaneous modular reduction. -/
def F : Nat := 2^183
def C : Nat := 2^115

def residues (u D T : Nat) : Nat :=
  let h := Nat.add (Nat.div F D) 1
  let q := Nat.div (Nat.land (Nat.mul T h) (Nat.mul (Nat.mul 255 F) u)) F
  Nat.land (Nat.sub (Nat.add T (Nat.mul C u)) (Nat.mul q D)) (Nat.mul (Nat.sub C 1) u)

def existsSlot (u pos : Nat) : Nat :=
  Nat.land (Nat.sub (Nat.mul (Nat.add C top) u) pos) (Nat.mul C u)

/-- The list of columns is fixed for a given number of positions. -/
def combine (D : Nat) : List Nat → List Nat → Nat → Nat
  | x::xs, p::ps, bits =>
    Nat.add (Nat.mul (Nat.mul (Nat.div D (Nat.pow p 3)) (Nat.mod bits (2^64))) x)
       (combine D xs ps (Nat.div bits (2^64)))
  | _,_,_ => 0

def verify (D : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | p::ps, bits =>
    let P := Nat.pow p 3
    let a := Nat.mod bits (2^64)
    Nat.ble (Nat.add a 1) P &&
      Nat.beq (Nat.mod (Nat.mul (Nat.div D P) a) P) 1 &&
        verify D ps (Nat.div bits (2^64))

def veto (u D T : Nat) : Bool :=
  let xs := residues u D T
  Nat.beq (existsSlot u xs) 0

def test3 (u a b' c p q r data : Nat) : Bool :=
  let ps := [p,q,r]
  let D := Nat.pow (Nat.mul p (Nat.mul q r)) 3
  verify D ps data && veto u D (combine D [a,b',c] ps data)

def proof3 (u a b' c p q : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | r::rs, data =>
    test3 u a b' c p q r data && proof3 u a b' c p q rs (Nat.div data stride)

end Fan
