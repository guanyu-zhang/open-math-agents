import PairBasis

namespace PowerFour.Blocks

theorem composeX {ps xs ys zs : List Nat} (e : xs ++ ys = ps)
    (h : slab xs zs = true) (k : slab ys zs = true) : slab ps zs = true := by
  subst ps
  exact glueX h k

theorem composeY {ps xs ys zs : List Nat} (e : ys ++ zs = ps)
    (h : slab xs ys = true) (k : slab xs zs = true) : slab xs ps = true := by
  subst ps
  exact glueY h k

theorem atOffsets {as bs : List Nat} {p q : Nat} {ds : List Nat}
    (h₁ : [p] = as) (h₂ : [q] = bs) (h₃ : ds = [1,2,3,4,5,6,7])
    (hi : Nat.beq (Nat.mod (Nat.mul (Nat.pow q 4) (inv p q)) (Nat.pow p 4)) 1 = true)
    (hs : ds.all (offset p q) = true) : slab as bs = true := by
  subst as
  subst bs
  subst ds
  exact offset_complete hi hs

end PowerFour.Blocks
