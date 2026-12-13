import Lean.Elab.Term

namespace Near.Load
open Lean Elab Term

initialize memory : IO.Ref (Nat × ByteArray) ← IO.mkRef (0,ByteArray.empty)

def build (arr : ByteArray) (base k : Nat) : Nat → Nat → Nat
  | 0, i => if i >= k then 0 else
    let off := base + 8*i
    (arr.extract off (off+8)).toUInt64LE!.toNat
  | d+1, i => if i >= k then 0 else
    let n := 2^d
    (build arr base k d (i+n) <<< (64*n)) + build arr base k d i

elab "nearRow " ident:num k:num r:num : term => do
  let n := k.getNat
  let (id,cache) ← memory.get
  let mut arr := cache
  if arr.isEmpty || id != ident.getNat then
    arr ← IO.FS.readBinFile s!"NR{ident.getNat}.bin"
    memory.set (ident.getNat,arr)
  let base := r.getNat*n*8
  if n > 8192 || base+n*8 > arr.size then throwError "invalid numeric data"
  return mkNatLit (build arr base n 13 0)
end Near.Load
