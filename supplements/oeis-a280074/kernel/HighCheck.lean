module

@[expose] public section
namespace BigPair

def radix : Nat := 2^192
def cut : Nat := 2^64
def scale : Nat := 2^118
def ones (k : Nat) := Nat.div (Nat.sub (Nat.pow radix k) 1) (Nat.sub radix 1)

def plane (u z j : Nat) :=
  let b := Nat.pow 2 j
  Nat.mul (Nat.div (Nat.land z (Nat.mul b u)) b) (Nat.sub radix 1)

def multiply (u z x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => Nat.add (multiply u z x j)
      (Nat.mul (Nat.land (plane u z j) x) (Nat.pow 2 j))

def product (u z x : Nat) :=
  multiply u z (multiply u z (multiply u z x 21) 21) 21

def margin (h Q : Nat) :=
  Nat.add (Nat.mul 421 cut)
    (Nat.mul (Nat.mul 420 (Nat.div 15629706728408103441375 (Nat.pow h 3))) (Nat.div scale Q))

def mark (u a Q delta : Nat) :=
  let y := Nat.add (Nat.mul a (Nat.mul 420 (Nat.div scale Q))) (Nat.mul delta u)
  let r := Nat.land y (Nat.mul (Nat.sub scale 1) u)
  Nat.div (Nat.land (Nat.sub (Nat.mul (Nat.add scale (Nat.mul 2 delta)) u) r)
    (Nat.mul scale u)) scale

def aside : List Nat → Nat
  | [] => 0
  | i::is => Nat.lor (Nat.pow radix i) (aside is)

/-- A bit in aside exempts a lane from the inverse and distance tests.
The same lane needs a separate proof before a whole interval is covered. -/
def verify (k h z q : Nat) (es : List Nat) (code : Nat) : Bool :=
  let Q := Nat.pow q 3
  let d := margin h Q
  let u := ones k
  let mask := Nat.mul (Nat.sub cut 1) u
  let a := Nat.land code mask
  let bits := mark u a Q d
  let w := Nat.add (Nat.add (product u z a) (Nat.mul (Nat.sub Q 1) u)) bits
  Nat.ble (Nat.add (Nat.mul 2 d) 1) scale &&
    Nat.beq bits (aside es) && Nat.beq w (Nat.mul (Nat.land (Nat.div w Q) mask) Q)

abbrev Row := Nat × List Nat

def valid (k h z : Nat) (t : Row) : Prop :=
  ∃ code, verify k h z t.1 t.2 code = true

def test (k h z : Nat) : List Row → List Nat → Bool
  | [], [] => true
  | [p], [x] => verify k h z p.1 p.2 x
  | [p,q], [x] => verify k h z p.1 p.2 x && verify k h z q.1 q.2 (Nat.div x cut)
  | p::q::r::s, x::xs =>
    verify k h z p.1 p.2 x && verify k h z q.1 q.2 (Nat.div x cut) &&
      verify k h z r.1 r.2 (Nat.div x (Nat.mul cut cut)) && test k h z s xs
  | _,_ => false

def complete (k h z : Nat) (rows : List Row) : Prop :=
  ∀ t ∈ rows, valid k h z t

theorem checked {k h z : Nat} {rows : List Row} (cs : List Nat)
    (ok : test k h z rows cs = true) : complete k h z rows := by
  induction cs generalizing rows with
  | nil =>
    cases rows with
    | nil => simp [complete]
    | cons p ps => simp [test] at ok
  | cons x xs ih =>
    cases rows with
    | nil => simp [test] at ok
    | cons p ps =>
      cases ps with
      | nil =>
        cases xs with
        | nil =>
          simp only [test] at ok
          intro t ht
          rw [List.mem_singleton] at ht
          subst t
          exact ⟨x,ok⟩
        | cons a as => simp [test] at ok
      | cons q qs =>
        cases qs with
        | nil =>
          cases xs with
          | nil =>
            simp only [test,Bool.and_eq_true] at ok
            intro t ht
            rcases List.mem_cons.mp ht with rfl|ht
            · exact ⟨_,ok.1⟩
            rw [List.mem_singleton] at ht
            subst t
            exact ⟨_,ok.2⟩
          | cons a as => simp [test] at ok
        | cons r rs =>
          simp only [test,Bool.and_eq_true] at ok
          intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · exact ⟨_,ok.1.1.1⟩
          rcases List.mem_cons.mp ht with rfl|ht
          · exact ⟨_,ok.1.1.2⟩
          rcases List.mem_cons.mp ht with rfl|ht
          · exact ⟨_,ok.1.2⟩
          exact ih ok.2 t ht

theorem merge {k h z : Nat} {xs ys : List Row}
    (a : complete k h z xs) (b : complete k h z ys) : complete k h z (xs ++ ys) :=
  fun t ht => (List.mem_append.mp ht).elim (a t) (b t)

end BigPair
