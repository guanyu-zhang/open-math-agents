import FourSearch
open PowerFour

def main (args : List String) : IO UInt32 := do
  let some id := args[0]?.bind String.toNat? | return 2
  let some jobs := args[1]?.bind String.toNat? | return 2
  let work := fun (ps : List Nat) => (ps.zipIdx.filter (fun v => v.2%jobs == id)).map Prod.fst
  let xs := work low
  let ys := work high
  let start ← IO.monoMsNow
  for p in xs do
    if !row p then
      IO.println s!"row {p} failed"
      return 1
  IO.println s!"Lane {id} low {xs.length} OK, {(← IO.monoMsNow)-start} ms"
  for p in ys do
    if !giant p then
      IO.println s!"giant {p} failed"
      return 1
  IO.println s!"Lane {id} high {ys.length} OK, total {(← IO.monoMsNow)-start} ms"
  return 0
