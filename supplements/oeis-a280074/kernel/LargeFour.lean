import FourSearch

namespace PowerFour

def carrier : Nat := 40729680599249024150621323470

def eligible (m : Nat) : Bool :=
  Nat.ble 12 m && !(Nat.beq (Nat.mod m 8) 0) &&
    !(Nat.beq (Nat.mod carrier (Nat.gcd m (Nat.pow carrier 2))) 0)

def coarse (y : Nat) : Bool :=
  !(Nat.ble 16 (Nat.mod (Nat.add y 7) 32) && Nat.ble y top && nearby largeProduct y)

def interval (a b : Nat) : Bool :=
  let ms := (List.range (Nat.add (Nat.div top (Nat.pow a 4)) 1)).filter eligible
  ((List.range' a (b-a)).filter good).all fun p =>
    ms.all fun m => coarse (Nat.mul (Nat.pow p 4) m)

end PowerFour
