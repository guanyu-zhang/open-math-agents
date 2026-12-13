import FanCheck

namespace Fan
open Cubic BatchCube

/-- Replicate a single bit as the low sixteen bits in every slot. -/
def choose (u value w : Nat) :=
  Nat.mul (Nat.div (Nat.land value (Nat.mul w u)) w) 65535

def liftBit (u value point w : Nat) : Nat :=
  Nat.add point (Nat.mul (Nat.land point (choose u value w)) (Nat.sub (Nat.pow 2 w) 1))

def light (u v : Nat) : Nat :=
  liftBit u v (liftBit u v (liftBit u v (liftBit u v u 1) 2) 4) 8

def markOne (u y p : Nat) : Nat :=
  let Q := Nat.pow p 3
  let a := Nat.add (Nat.div b Q) 1
  let z := Nat.mul (Nat.land (Nat.mul y a) (Nat.mul (Nat.sub b 1) u)) Q
  let w := Nat.mul b (2^36)
  let select := choose u (Nat.sub (Nat.mul (Nat.add w (Nat.sub (Nat.mul 15 b) 1)) u) z) w
  let r := Nat.div (Nat.land z (Nat.mul (Nat.mul 15 b) u)) b
  Nat.land select (light u r)

def paintAll (u y : Nat) : List Nat → Nat → Nat
  | [], mask => mask
  | q::qs, mask => paintAll u y qs (Nat.lor mask (markOne u y q))

def streaks (u y mask : Nat) (primes : List Nat) :=
  let z := light u (Nat.land (Nat.add y (Nat.mul 8 u)) (Nat.mul 15 u))
  let v := paintAll u y primes (Nat.lor z mask)
  streak false v

def last (v x : Nat) : Bool :=
  [0,1,2,3,4,5,6,7].all fun j => !v.testBit j || reject (x-j)

def descend : Nat → Nat → Nat → Bool
  | 0, v, x => Nat.beq v 0 || last (Nat.mod v stride) (Nat.mod x stride)
  | n+1, v, x =>
    Nat.beq v 0 ||
      let s := Nat.pow stride (Nat.pow 2 n)
      descend n (Nat.mod v s) (Nat.mod x s) && descend n (Nat.div v s) (Nat.div x s)

def selected (u x mask : Nat) (primes : List Nat) : Nat :=
  let y := Nat.land (Nat.add x (Nat.mul 7 u)) (Nat.mul (Nat.sub (2^76) 1) u)
  Nat.land (streaks u y mask primes) (Nat.mul (Nat.div (existsSlot u x) C) 255)

def block (depth u x mask : Nat) (primes : List Nat) : Bool :=
  Nat.beq (existsSlot u x) 0 || descend depth (selected u x mask primes) x

def group (u D x mask : Nat) (primes : List Nat) (depth : Nat) : Nat → Bool
  | 0 => true
  | n+1 => block depth u (Nat.add x (Nat.mul (Nat.mul n D) u)) mask primes &&
    group u D x mask primes depth n

end Fan
