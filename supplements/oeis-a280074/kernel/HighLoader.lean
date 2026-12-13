module

public meta import Lean.Elab.Term

public meta section

namespace BigPair.Load
open Lean Elab Term

/-- Numeric data for one module at a time. The kernel checks these numbers. -/
initialize buffer : IO.Ref (Nat × ByteArray) ← IO.mkRef (0,ByteArray.empty)

def packed (arr : ByteArray) (base k : Nat) : Nat → Nat → Nat
  | 0, i =>
    if i >= k then 0 else
    let j := base + i*24
    let s := (arr.extract j (j+8)).toUInt64LE!.toNat
    let t := (arr.extract (j+8) (j+16)).toUInt64LE!.toNat
    let u := (arr.extract (j+16) (j+24)).toUInt64LE!.toNat
    (u <<< 128) + (t <<< 64) + s
  | d+1, i =>
    if i >= k then 0 else
    let n := 2^d
    (packed arr base k d (i+n) <<< (192*n)) + packed arr base k d i

elab "packedRow " ident:num k:num r:num : term => do
  let n := k.getNat
  let (id,cached) ← buffer.get
  let mut arr := cached
  if arr.isEmpty || id != ident.getNat then
    arr ← IO.FS.readBinFile s!"HP{ident.getNat}.bin"
    buffer.set (ident.getNat,arr)
  let base := r.getNat*n*24
  if n > 8192 || base+n*24 > arr.size then throwError "invalid pack size"
  return mkNatLit (packed arr base n 13 0)
end BigPair.Load
