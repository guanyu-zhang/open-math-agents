import ThreeSearch

def main (args : List String) : IO UInt32 := do
  let [id,a,b,c,d] := args.filterMap String.toNat? | return 1
  let ps := Cubic.mid a (b-a)
  let qs := Cubic.small.filter (fun q => c ≤ q && q < d)
  let out ← IO.FS.Handle.mk s!"HP{id}.bin" .write
  for q in qs do
    let Q := q^3
    let mut buf := ByteArray.emptyWithCapacity (24*ps.length)
    for p in ps do
      let v := (Cubic.inverse Q (p^3)).toUInt64
      for t in [:8] do
        buf := buf.push (v >>> (8*t).toUInt64).toUInt8
      for _ in [:16] do
        buf := buf.push 0
    out.write buf
  return 0
