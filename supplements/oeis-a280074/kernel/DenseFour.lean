import FourSearch

namespace PowerFour.Dense

def positions : List Nat := [0,1,2,3,4,5,6,7]
def tiny : List Nat := [2,3,5,7,11,13,17,19]

def inverse (p s : Nat) : Nat :=
  let P := Nat.pow p 4
  let a := Nat.mod (Nat.pow (Nat.mod s p) (Nat.sub p 2)) p
  refineInv P s (refineInv P s a)

def walk (t : Nat) : List Nat → List Nat → Nat → Nat → Bool
  | [], _, y, s =>
      Nat.ble (Nat.add top 1) s &&
        !(Nat.ble y top && possible smallProduct (Nat.add y t))
  | i::is, ps, y, s =>
      ps.all fun p =>
        let P := Nat.pow p 4
        let a := inverse p s
        let j := Nat.mod (Nat.mul (Nat.sub P (Nat.mod (Nat.add y i) P)) a) P
        Nat.beq (Nat.mod (Nat.mul s a) P) 1 &&
          walk t is (ps.erase p) (Nat.add y (Nat.mul s j)) (Nat.mul s P)

def initial (t p : Nat) : Bool :=
  match positions.erase t with
  | [] => false
  | i::is =>
      let P := p^4
      let a := inverse p 1
      Nat.beq (1*a%P) 1 &&
        walk t is (tiny.erase p) ((P-(0+i)%P)*a%P) (1*P)

end PowerFour.Dense
