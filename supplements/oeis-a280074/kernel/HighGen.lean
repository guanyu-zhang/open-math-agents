import HighCheck
import ThreeSearch

open BigPair

def put64 (b : ByteArray) (a : Nat) : ByteArray := Id.run do
  let v := a.toUInt64
  let mut r := b
  for j in [:8] do
    r := r.push (v >>> (8*j).toUInt64).toUInt8
  return r

def run (file h stop l r : Nat) : IO UInt32 := do
  let ps := (Cubic.mid h (stop-h)).toArray
  let qs := (Cubic.mid l (r-l)).toArray
  if ps.size > 8192 || ps.isEmpty || qs.isEmpty then return 1
  let dest ← IO.FS.Handle.mk s!"HP{file}.bin" .write
  let rows ← IO.FS.Handle.mk s!"HP{file}.table" .write
  rows.putStrLn s!"{h} {stop} {l} {r}"
  rows.putStrLn (toString ps.toList)
  let k := ps.size
  for j in [:((qs.size+2)/3)] do
    let mut values := #[]
    for t in [:3] do
      let mut vals := Array.emptyWithCapacity k
      if 3*j+t < qs.size then
        let q := qs[3*j+t]!
        let Q := q^3
        let d := margin h Q
        if 2*d >= scale then return 2
        let f := 420*(scale/Q)
        let mut misses := #[]
        for i in [:k] do
          let p := ps[i]!
          let a := Cubic.inverse Q (p^3)
          if (a*f+d)%scale ≤ 2*d then
            misses := misses.push i
            vals := vals.push 0
          else
            vals := vals.push a
        rows.putStrLn s!"{q} {misses.toList}"
      else
        vals := Array.replicate k 0
      values := values.push vals
    let mut bytes := ByteArray.emptyWithCapacity (k*24)
    for i in [:k] do
      for t in [:3] do
        bytes := put64 bytes values[t]![i]!
    dest.write bytes
  return 0

def main (args : List String) : IO UInt32 := do
  let [a,b,c,d,e] := args.filterMap String.toNat? | return 1
  run a b c d e
