import ThreeLow

open Cubic

/-- Split a list into g disjoint residue classes of indices. -/
def lane (j g : Nat) (ps : List Nat) : List Nat :=
  (ps.zipIdx.filter fun e => e.2 % g == j).map Prod.fst

def checkGroup (kind : String) (j g : Nat) : IO UInt32 := do
  let ms := mid 3001 1197000
  let xs := if kind == "large" then lane j g ms.reverse
    else if kind == "huge" then
      giant (1200001 + 9720852*j/g) (9720852*(j+1)/g - 9720852*j/g)
    else if kind == "low" then lane j g ((small ++ ms).filter (fun p => ![19,43,109,401].contains p))
    else if kind == "probe" then lane j g [401,109,43,19]
    else []
  if xs.isEmpty then return 1
  let f := if kind == "large" then large ms else if kind == "huge" then huge else low
  let out ← IO.getStdout
  let mut k := 0
  let mut event ← IO.monoMsNow
  for p in xs do
    if !f p then
      IO.println s!"failure {kind} {j}/{g} p={p} index={k}"
      return 1
    k := k+1
    let now ← IO.monoMsNow
    if now-event ≥ 120000 then
      IO.println s!"checked {kind} {j}/{g} count={k} through={p}"
      out.flush
      event := now
  IO.println s!"complete {kind} {j}/{g} count={k}"
  return 0

def main (args : List String) : IO UInt32 := do
  let some kind := args[0]? | return 1
  let some j := args[1]?.bind String.toNat? | return 1
  let some g := args[2]?.bind String.toNat? | return 1
  if j ≥ g then return 1
  checkGroup kind j g
