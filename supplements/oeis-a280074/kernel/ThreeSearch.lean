import MidCheck
import FourSearch

namespace Cubic

def top : Nat := 15629706728408103441375

def rootStep : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | k+1, r, a =>
    let b := (a+r/a)/2
    if a ≤ b then a else rootStep k r b

/-- A successful test rules out squares of integers greater than one. -/
def nonSquare (r : Nat) : Bool :=
  r == 1 ||
    let a := rootStep 48 r (2^38)
    Nat.ble (a*a+1) r && Nat.ble (r+1) ((a+1)*(a+1))

def roughTest : Nat → Nat → Nat → Bool
  | 0, r, d => Nat.ble (r+1) (d*d*d)
  | k+1, r, d =>
    Nat.ble (r+1) (d*d*d) ||
      ((!(r%d == 0) || (!(r/d%d == 0) && nonSquare (r/d))) && roughTest k r (d+1))

/-- In three rounds strip one layer of every prime dividing M.
An exponent exactly two would occur in the second layer and not the third. -/
def noTwo (M bound fuel t : Nat) : Bool :=
  let u := t / Nat.gcd t M
  let b := Nat.gcd u M
  let v := u / b
  let c := Nat.gcd v M
  let r := v / c
  c%b == 0 && roughTest fuel r (bound+1) && Nat.gcd r M == 1 && nonSquare r

def reject (n : Nat) : Bool :=
  [0,1,2,3,4,5,6,7].any (fun i => noTwo PowerFour.smallProduct 40000 0 (n+i)) ||
  [0,1,2,3,4,5,6,7].any (fun i => noTwo PowerFour.largeProduct 250018 0 (n+i)) ||
  [0,1,2,3,4,5,6,7].any (fun i => noTwo PowerFour.largeProduct 250018 25100000 (n+i))

def paint : List Nat → Nat → Nat → Nat
  | [], _, v => v
  | p::ps, u, v =>
    let r := u % (p*p*p)
    paint ps u (if Nat.ble r 14 then v ||| (1 <<< r) else v)

/-- A set bit records a consecutive substring, starting at that bit. -/
def twice (v d : Nat) := v &&& (v >>> d)

def relax (v w d : Nat) :=
  (w &&& (v >>> d)) ||| (v &&& (w >>> d))

def streak (loose : Bool) (v : Nat) : Nat :=
  let a := twice v 1
  let b := twice a 2
  if loose then
    let h := v ||| (v >>> 1)
    relax b (relax a h 2) 4
  else twice b 4

def window (loose : Bool) (u mask : Nat) : Bool :=
  let j := (u+8)%16
  Nat.beq j 15 ||
    let z := mask ||| (1 <<< j)
    let w := streak loose z
    Nat.beq w 0 ||
      [0,1,2,3,4,5,6,7].all (fun k => !w.testBit k || reject (u-(k+7)))

def localCheck (loose : Bool) (ps : List Nat) (u mask : Nat) : Bool :=
  window loose u (paint ps u mask)

def inverseAux (m : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | k+1, a, b, h, t =>
    if b == 1 then t else
    if b == 0 then 0 else
    let c := h+(a/b)*t
    let r := a%b
    if r == 1 then m-c else
    if r == 0 then 0 else
    inverseAux m k r (b%r) c (t+(b/r)*c)

def inverse (m a : Nat) : Nat := inverseAux m 80 m (a%m) 0 1

def small : List Nat := (List.range' 3 2998).filter (fun p =>
  if p ≤ 55 then [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53].contains p
  else Nat.gcd p 12696403353658275925965100847566516959580321051449436762275840000000000000 == 1)

def mid (start len : Nat) : List Nat := (List.range' start len).filter
  (fun p => Nat.beq (Nat.gcd p (List.range' 1 1100).prod) 1)

def giant (start len : Nat) : List Nat := (List.range' start len).filter
  (fun p => Nat.beq (Nat.gcd p (List.range' 1 3305).prod) 1)

def huge (p : Nat) : Bool :=
  let P := p*p*p
  MidCube.coeffs.all fun m =>
    let x := P*m
    !Nat.ble x top || localCheck true small (x+7) 128

def across (P Q d : Nat) (qs : List Nat) (lim : Nat) (k : Nat) : Bool :=
  let s := P*Q
  let mask := 128 ||| (1 <<< d)
  if Nat.ble k lim then
    (List.range ((lim-k)/Q+1)).all fun i =>
      localCheck true qs (P*k+7+s*i) mask
  else true

/-- Only the two largest chosen bases in (3000,1200000] are needed.
The other non-giant bases are all smaller than the second. -/
def double (P lim q : Nat) (qs : List Nat) : Bool :=
  let Q := q*q*q
  let a := inverse Q P
  let f := a*420%Q
  (P*a%Q == 1) &&
    ((Nat.ble (420*lim+1) f && Nat.ble (f+420*lim+1) Q) ||
      [1,2,3,4,5,6,7].all (fun j =>
        let k := a*j%Q
        across P Q (7+j) qs lim k &&
        across P Q (7-j) qs lim ((Q-k)%Q)))

def largeTail (p P lim : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | q::qs, seen =>
    Nat.ble p q || (double P lim q seen && largeTail p P lim qs (q::seen))

def large (ms : List Nat) (p : Nat) : Bool :=
  let P := p*p*p
  largeTail p P (top/P) ms small

end Cubic
