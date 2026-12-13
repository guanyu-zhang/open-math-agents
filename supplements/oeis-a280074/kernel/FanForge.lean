import FanRange
import Lean.Elab.Term

namespace Fan.Forge
open Lean Elab Term

def data (ps : List ℕ) : ℕ :=
  let d := ps.prod^3
  ps.foldr (fun p x => Cubic.inverse (p^3) (d / p^3) + (x <<< 64)) 0

def stack (ps : List ℕ) (d : ℕ) (qs : List ℕ) :=
  qs.foldr (fun q x => data (ps++[q]) + (x <<< (64*d))) 0

def row (limit : ℕ) : ℕ → List ℕ → List ℕ → Expr
  | 0,_,_ => Lean.mkConst ``Work.halt
  | fuel+1,ps,rs =>
    let d := ps.length+1
    let m := ps.prod
    let front := (rs.take (rs.length-(7-d))).takeWhile (fun p => d == 7 || limit ≤ m*p)
    match front with
    | [] =>
      match rs with
      | [] => Lean.mkConst ``Work.halt
      | p::qs => if d+rs.length ≤ 7 then Lean.mkConst ``Work.halt else
        mkApp2 (Lean.mkConst ``Work.step) (row limit fuel (ps++[p]) qs) (row limit fuel ps qs)
    | _::_ =>
      mkApp3 (Lean.mkConst ``Work.many) (mkNatLit front.length) (mkNatLit (stack ps d front))
        (row limit fuel ps (rs.drop front.length))

elab "workRows " q:num l:num r:num limit:num : term => do
  let ps := entries l.getNat r.getNat
  let rs := options q.getNat
  let ws := ps.map fun p => row limit.getNat (rs.length+1) [p,q.getNat] rs
  let ty := Lean.mkConst ``Work
  return ws.foldr (fun w tail => mkApp3 (Lean.mkConst ``List.cons [.zero]) ty w tail)
    (mkApp (Lean.mkConst ``List.nil [.zero]) ty)

end Fan.Forge
