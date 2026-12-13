import ThreeSearch

namespace Cubic

def sweep (ps : List Nat) (x s mask : Nat) : Bool :=
  (List.range ((top-x)/s+1)).all fun i =>
    localCheck false ps (x+7+s*i) mask

def each (need : Nat) (f : Nat → List Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | len, p::ps =>
    !Nat.ble need len || (f p ps && each need f (len-1) ps)

def joinNext (x s lo hi mask : Nat)
    (f : List Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (p : Nat) (ps : List Nat) : Bool :=
  let q := p*p*p
  let a := inverse q s
  let r := (x+7)%q
  s*a%q == 1 &&
    (List.range' (hi-7) (lo+8-(hi-7))).all fun j =>
      mask.testBit j ||
        let t := ((j+q-r)*a)%q
        let y := x+s*t
        !Nat.ble y top || f ps y (s*q) (min lo j) (max hi j) (mask ||| (1 <<< j))

/-- The first selected base is the largest one. The remaining bases
form a subsequence of the descending list supplied to this recursion.
All central values are of the form x+s*k. -/
def walk : Nat → List Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, x, s, _, _, mask => sweep [] x s mask
  | k+1, ps, x, s, lo, hi, mask =>
    if Nat.ble (7800000^3) s then sweep ps x s mask
    else each (k+1) (joinNext x s lo hi mask (walk k)) ps.length ps

def low (p : Nat) : Bool :=
  let qs := if Nat.ble 3001 p then small.reverse else small.reverse.filter (fun q => q < p)
  walk 6 qs 0 (p*p*p) 7 7 128

end Cubic
