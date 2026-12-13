import FanLayout
import Lean.Elab.Term

namespace Fan
open Lean Elab Term

/-- Materialize the columns only once. The generated equality for each
plate independently checks all of its digits by kernel reduction. -/
elab "plateValue " d:num k:num i:num : term => do
  let l := d.getNat
  let m := k.getNat
  let xs := (extend m [])[i.getNat]!
  let a := make l ((extend (l-m) xs).filter (fun js => js.contains 0))
  return mkApp3 (mkConst ``Plate.mk) (mkNatLit a.width) (toExpr a.cols) (mkNatLit a.marks)

deriving instance DecidableEq for Plate

theorem attach {a b : Plate} {xs ys : List Plate} (h : a = b)
    (e : xs = ys) : a::xs = b::ys := by rw [h,e]

end Fan
