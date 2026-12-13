import VectorCore
import VectorStreak
import ThreeTable

namespace BatchCube

open Cubic

set_option maxRecDepth 30000 in
theorem odds_eq : odds = small := by decide +kernel

theorem small_lo (q : ℕ) (h : q ∈ small) : 3 ≤ q := by
  obtain ⟨i,_,eq⟩ := List.mem_range'.mp (List.mem_filter.mp h).1
  omega

theorem small_len : small.length ≤ 512 := by
  rw [← odds_eq]
  decide +kernel

def fetch : List ℕ → ℕ → ℕ
  | [],_ => 0
  | p::_,0 => p
  | _::ps,i+1 => fetch ps i

theorem fetch_mem {ps : List ℕ} {i : ℕ} (hi : i < ps.length) : fetch ps i ∈ ps := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [fetch]
    | succ i =>
      rw [fetch]
      exact List.mem_cons_of_mem p (ih (by simpa using hi))

theorem fetch_index {ps : List ℕ} {p : ℕ} (hp : p ∈ ps) :
    ∃ i < ps.length, fetch ps i = p := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    rcases List.mem_cons.mp hp with h|h
    · exact ⟨0,by simp,by simp [fetch,h]⟩
    obtain ⟨i,hi,ei⟩ := ih h
    exact ⟨i+1,by simpa using hi,ei⟩

theorem encode_eq (ps : List ℕ) :
    encode ps = vec ps.length (fun i => (fetch ps i)^3) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p^3+stride*encode ps = vec (ps.length+1) _
    rw [ih,vec]
    rfl

theorem block_ok {ps : List ℕ} {m : ℕ}
    (len : ps.length ≤ 8192)
    (cap : ∀ p ∈ ps, p^3*m+7 < err)
    (checked : check ps.length odds (encode ps) m = true)
    {p : ℕ} (hp : p ∈ ps) : localCheck true small (p^3*m+7) 128 = true := by
  obtain ⟨i,hi,he⟩ := fetch_index hp
  let f := fun j => (fetch ps j)^3*m+7
  have bd (j : ℕ) (hj : j < ps.length) : f j < err := cap _ (fetch_mem hj)
  have bds : bounded ps.length f := fun j hj => (bd j hj).trans (by decide : err < stride)
  have eq : f i = p^3*m+7 := by simp [f,he]
  rw [← eq]
  rcases lt_or_ge (score (f i) small) (5*b) with l|l
  · exact quick (bd i hi) small_lo l
  have flag := flag_hit hi bd small_lo small_len l
  change inspect 13
    (flags (unitVec ps.length) (encode ps*m+7*unitVec ps.length) odds)
    (encode ps*m+7*unitVec ps.length) = true at checked
  have e : encode ps*m+7*unitVec ps.length = vec ps.length f := by
    rw [encode_eq,vec_mul,broadcast,vec_add]
  rw [e,odds_eq] at checked
  have chk := inspect_ok (show i < 2^13 from hi.trans_le len) flag checked
  rwa [vec_digit bds hi] at chk

def Ready (a b' : ℕ) : Prop :=
  ∀ p ∈ giants, a ≤ p → p < b' → huge p = true

theorem valid {a n : ℕ} (v : Valid a n) : Ready a (a+n) := by
  obtain ⟨k,z,s,t⟩ := v
  simp only [sliceOK,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at s
  obtain ⟨⟨⟨⟨len,el⟩,ez⟩,limit⟩,_⟩ := s
  subst k z
  intro p hp lo hi
  have mem : p ∈ giant a n := List.mem_filter.mpr
    ⟨List.mem_range'.mpr ⟨p-a,by omega,by omega⟩,(List.mem_filter.mp hp).2⟩
  unfold huge
  apply List.all_eq_true.mpr
  intro m hm
  change (!Nat.ble (p*p*p*m) top || localCheck true small (p*p*p*m+7) 128) = true
  rw [show p*p*p=p^3 by ring,Bool.or_eq_true,Bool.not_eq_true']
  by_cases bound : Nat.ble (p^3*m) top = true
  · right
    have ba : a^3*m ≤ top :=
      (Nat.mul_le_mul_right m (Nat.pow_le_pow_left lo 3)).trans (Nat.ble_eq.mp bound)
    have hms : m ∈ rightMs a := List.mem_filter.mpr ⟨hm,Nat.ble_eq.mpr ba⟩
    apply block_ok len _ (List.all_eq_true.mp t m hms) mem
    intro q hq
    obtain ⟨j,hj,eq⟩ := List.mem_range'.mp (List.mem_filter.mp hq).1
    have le := Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by omega : q ≤ 2*a) 3)
    rw [show (2*a)^3*m=8*(a^3*m) by ring] at le
    unfold err top at *
    omega
  left
  cases e : Nat.ble (p^3*m) top with
  | false => rfl
  | true => exact (bound e).elim

theorem join {a b' c : ℕ} (l : Ready a b') (r : Ready b' c) : Ready a c := by
  intro p hp lo hi
  rcases lt_or_ge p b' with h|h
  · exact l p hp lo h
  exact r p hp h hi

end BatchCube
