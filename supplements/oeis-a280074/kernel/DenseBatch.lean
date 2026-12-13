import Dense0
import Dense1
import Dense2
import Dense3
import Dense4
import Dense5
import Dense6
import Dense7

namespace PowerFour.Dense

theorem covered (t : Nat) (h : t < 8) : tiny.all (initial t) = true := by
  have all : positions.all (fun i => tiny.all (initial i)) = true := by
    simp only [positions,List.all_cons,List.all_nil,all0,all1,all2,all3,
      all4,all5,all6,all7,Bool.and_self]
  have ht : ∀ j < 8, j ∈ positions := by decide +kernel
  exact List.all_eq_true.mp all t (ht t h)

end PowerFour.Dense
