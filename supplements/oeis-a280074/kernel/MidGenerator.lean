import MidCheck

open MidCube

def scale : Nat := 2^96

def root (m n : Nat) : Nat :=
  let h := scale^3*n/m
  (List.range 20).foldl (fun x _ => (2*x+h/(x*x))/3) scale

def converge : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, c, d => c+d*1099511627776
  | k+1, x, y, a, b, c, d =>
    let t := x/y
    if y == 0 || (2^36 : Nat) < b+t*d then c+d*1099511627776
    else converge k y (x%y) c d (a+t*c) (b+t*d)

def approximation (m n : Nat) : Nat := converge 100 (root m n) scale 0 1 1 0

def chunkName (i : Nat) : String := "MidPart" ++ toString i

def groupText (op : String) (xs : List String) : Nat → String
  | 0 => ""
  | d+1 =>
    if xs.length ≤ 1 then xs.headD "" else
    let a := groupText op (xs.take (xs.length/2)) d
    let b := groupText op (xs.drop (xs.length/2)) d
    if op.isEmpty then "(mergeRows " ++ a ++ " " ++ b ++ ")" else "(" ++ a ++ op ++ b ++ ")"

def main (args : List String) : IO UInt32 := do
  let size := (args[0]?.bind String.toNat?).getD 8
  if size == 0 then return 1
  let count := (coeffs.length+size-1)/size
  let mut names := #[]
  for i in [:count] do
    let ms := (coeffs.drop (i*size)).take size
    let name := chunkName i
    names := names.push name
    let mut lines := #[]
    for m in ms do
      let ns := coeffs.filter (fun n => n ≤ m)
      let cs := ns.map (approximation m)
      if !validRow m cs then
        for n in ns do
          if !verify m n (approximation m n) then
            IO.println s!"failed {m} {n} {approximation m n}"
            return 1
        return 1
      lines := lines.push (toString cs)
    let header := s!"import MidCheck\n\nnamespace MidCube.{name}\n\nset_option maxRecDepth 200000\nset_option maxHeartbeats 200000000\n\n"
    let part := s!"def part : List Nat := {ms}\n\n"
    let rows := "noncomputable def rows : List (List Nat) := [\n  " ++ String.intercalate ",\n  " lines.toList ++ "]\n\n"
    let check := "set_option maxHeartbeats 200000000 in\nset_option maxRecDepth 200000 in\ntheorem checked : validGroup part rows = true := by decide +kernel\n\n"
    IO.FS.writeFile (name ++ ".lean") (header ++ part ++ rows ++ check ++ s!"end MidCube.{name}\n")
  let files := names.toList
  let imports := String.join (files.map (fun n => s!"import {n}\n"))
  let parts := groupText " ++ " (files.map (fun n => n ++ ".part")) files.length
  let batch := groupText "" (files.map (fun n => "(part_sound " ++ n ++ ".checked)")) files.length
  let cert := "\nnamespace MidCube\n\nset_option maxRecDepth 200000 in\nset_option maxHeartbeats 30000000 in\ntheorem partition : coeffs = " ++ parts ++ " := by decide +kernel\n\n"
  let endthm := "theorem mergeRows {xs ys : List ℕ} (x : certifiedRows xs) (y : certifiedRows ys) : certifiedRows (xs ++ ys) := certified_append.mpr ⟨x,y⟩\n\nset_option maxHeartbeats 30000000 in\ntheorem certified : certifiedRows coeffs := by\n  rw [partition]\n  exact " ++ batch ++ "\n\nend MidCube\n"
  IO.FS.writeFile "MidBatch.lean" ("import MidProof\n" ++ imports ++ cert ++ endthm)
  IO.println s!"rows {coeffs.length}, modules {count}"
  return 0
