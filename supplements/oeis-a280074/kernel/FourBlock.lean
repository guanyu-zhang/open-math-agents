import FourLogic

namespace PowerFour

def valid (p : ℕ) : Bool :=
  Nat.beq (largeProduct%p) 0 && !(Nat.beq (largeProduct%(p*p)) 0)

def panel (u v : ℕ) : Bool :=
  ((List.range' u v).filter good).all valid

theorem join {u v w : ℕ} (h : panel u v = true) (k : panel (u+v) w = true) :
    panel u (v+w) = true := by
  unfold panel at *
  rw [← List.range'_append_1, List.filter_append, List.all_append, h, k]
  rfl

end PowerFour
