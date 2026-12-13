import ThreeMasks
import ThreeLow

namespace Cubic

theorem choice {p : ℕ} {ps bs : List ℕ} {f : ℕ → List ℕ → Bool}
    (h : each (bs.length+1) f ps.length ps = true) (hs : (p::bs).Sublist ps) :
    ∃ rs, bs.Sublist rs ∧ f p rs = true := by
  induction ps with
  | nil => have := hs.length_le; simp at this
  | cons a ps ih =>
    have len : bs.length+1 ≤ (a::ps).length := hs.length_le
    rw [each,Nat.ble_eq.mpr len] at h
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,List.length_cons,
      Nat.add_sub_cancel] at h
    rcases List.sublist_cons_iff.mp hs with k|⟨r,hr,hsr⟩
    · exact ih h.2 k
    obtain ⟨rfl,rfl⟩ := List.cons.inj hr
    exact ⟨ps,hsr,h.1⟩

theorem step_index {x s i p j y : ℕ}
    (hl : 3 ≤ p) (hd : p^3 ∣ y) (hy : x+s*i+7 = j+y)
    (ha : s*inverse (p*p*p) s%(p*p*p) = 1) :
    i%(p*p*p) = ((j+(p*p*p)-(x+7)%(p*p*p))*inverse (p*p*p) s)%(p*p*p) := by
  let q := p*p*p
  have hq : 1 < q := by
    rw [show q=p^3 by unfold q; ring]
    exact lt_of_lt_of_le (by decide : 1 < 3^3) (Nat.pow_le_pow_left hl 3)
  have dy : q ∣ y := by simpa [q,pow_succ] using hd
  apply PowerFour.recover hq ha
  apply (Nat.mod_modEq (x+7) q).symm.add_left_cancel
  rw [Nat.add_sub_of_le (le_trans (Nat.mod_lt (x+7) (by omega : 0 < q)).le (by omega : q ≤ j+q))]
  rw [show x+7+s*i = j+y by omega]
  exact ((Nat.modEq_zero_iff_dvd.mpr dy).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm).add_left j

theorem propagate {x s i lo hi mask p y n : ℕ} {ps : List ℕ}
    {f : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : joinNext x s lo hi mask f p ps = true)
    (hs : 0 < s) (hu : x+s*i ≤ top) (ha : n ≤ x+s*i) (hb : x+s*i ≤ n+7)
    (bounds : x+s*i+7-(n+7) ≤ lo ∧ hi ≤ x+s*i+7-n)
    (hy : n ≤ y) (hy' : y ≤ n+7)
    (notset : mask.testBit (x+s*i+7-y) = false)
    (hp : 3 ≤ p) (hd : p^3 ∣ y) :
    ∃ v w k, 0 < w ∧ x+s*i = v+w*k ∧
      f ps v w (min lo (x+s*i+7-y)) (max hi (x+s*i+7-y))
        (mask ||| (1 <<< (x+s*i+7-y))) = true := by
  let j := x+s*i+7-y
  have hj : j ∈ List.range' (hi-7) (lo+8-(hi-7)) := by
    unfold j
    exact List.mem_range'.mpr ⟨x+s*i+7-y-(hi-7),by omega,by omega⟩
  unfold joinNext at h
  simp only [Bool.and_eq_true, beq_iff_eq,List.all_eq_true] at h
  have hk := h.2 j hj
  have he := step_index (x:=x) (i:=i) (s:=s) (j:=j) hp hd (by unfold j; omega) h.1
  let q := p*p*p
  have split : x+s*i = x+s*(i%q)+s*q*(i/q) := by
    calc
      _ = x+s*(i%q+q*(i/q)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have ll : x+s*(i%q) ≤ top := by omega
  have ns : mask.testBit j = false := notset
  change (mask.testBit j || (!Nat.ble (x+s*(((j+q-(x+7)%q)*inverse q s)%q)) top ||
    f ps (x+s*(((j+q-(x+7)%q)*inverse q s)%q)) (s*q) (min lo j) (max hi j)
      (mask ||| (1 <<< j)))) = true at hk
  change i%q=((j+q-(x+7)%q)*inverse q s)%q at he
  rw [ns,← he,Nat.ble_eq.mpr ll] at hk
  exact ⟨_,_,_,Nat.mul_pos hs (show 0 < q by unfold q; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)),split,hk⟩

def site (n z y : ℕ) : Prop := n ≤ y ∧ y ≤ n+7 ∧ y ≠ z

def pending (n z u m : ℕ) (g : ℕ → ℕ) (bs : List ℕ) : Prop :=
  (∀ y, site n z y → m.testBit (u-y) = false →
     g y ∈ bs ∧ 3 ≤ g y ∧ (g y)^3 ∣ y) ∧
  (∀ p ∈ bs, ∃ y, site n z y ∧ m.testBit (u-y) = false ∧ g y = p)

theorem unique_site {n z y w p : ℕ} (hy : site n z y) (hw : site n z w)
    (hp : 3 ≤ p) (h : p^3 ∣ y) (k : p^3 ∣ w) : y = w := by
  have high := Nat.pow_le_pow_left hp 3
  unfold site at *
  rcases lt_trichotomy y w with l|l|l
  · have := Nat.le_of_dvd (by omega : 0 < w-y) (Nat.dvd_sub k h)
    omega
  · exact l
  have := Nat.le_of_dvd (by omega : 0 < y-w) (Nat.dvd_sub h k)
  omega

theorem pending.advance {n z u m p : ℕ} {g : ℕ → ℕ} {bs : List ℕ}
    (h : pending n z u m g (p::bs)) (nd : (p::bs).Nodup) (hu : n+7 ≤ u) :
    ∃ y, site n z y ∧ m.testBit (u-y) = false ∧ 3 ≤ p ∧ p^3 ∣ y ∧
      pending n z u (m ||| (1 <<< (u-y))) g bs := by
  obtain ⟨y,hy,hm,ep⟩ := h.2 p (by simp)
  obtain ⟨_,hp,hd⟩ := h.1 y hy hm
  rw [ep] at hp hd
  refine ⟨y,hy,hm,hp,hd,?_,?_⟩
  · intro t ht clear
    simp only [← Bool.not_eq_true,add_bit,not_or] at clear
    obtain ⟨mem,lo,dv⟩ := h.1 t ht (by simpa using clear.1)
    refine ⟨(List.mem_cons.mp mem).resolve_left ?_,lo,dv⟩
    intro he
    rw [he] at dv
    exact clear.2 (by rw [unique_site ht hy hp dv hd])
  · intro q hq
    obtain ⟨t,ht,cl,eq⟩ := h.2 q (by simp [hq])
    refine ⟨t,ht,?_,eq⟩
    rw [← Bool.not_eq_true,add_bit,not_or]
    refine ⟨by simp [cl],?_⟩
    intro he
    have ht' := ht.2.1
    have hy' := hy.2.1
    have et : t=y := by omega
    rw [et,ep] at eq
    exact (List.nodup_cons.mp nd).1 (eq.symm ▸ hq)

theorem sweep_sound {n z x s i m : ℕ} {ps bs : List ℕ} {g : ℕ → ℕ}
    (hc : sweep ps x s m = true) (hs : 0 < s) (hu : x+s*i ≤ top)
    (ha : n ≤ x+s*i) (hb : x+s*i ≤ n+7)
    (hz : n ≤ z) (hz' : z ≤ n+7) (he : z%16=8)
    (h : pending n z (x+s*i+7) m g bs) (sub : bs.Sublist ps) : reject n = true := by
  have hk : i ≤ (top-x)/s := by rw [Nat.le_div_iff_mul_le hs,mul_comm]; omega
  have chk := List.all_eq_true.mp hc i (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  change localCheck false ps (x+7+s*i) m = true at chk
  rw [show x+7+s*i=x+s*i+7 by omega] at chk
  refine detects (e:=0) (by omega) (by omega) hz hz' he ?_ chk
  intro y l u ne _
  cases H : m.testBit (x+s*i+7-y) with
  | true => exact Or.inl rfl
  | false =>
    obtain ⟨mem,lo,dv⟩ := h.1 y ⟨l,u,ne⟩ H
    exact Or.inr ⟨g y,sub.subset mem,lo,dv⟩

set_option maxHeartbeats 2500000 in
theorem walk_sound {n z x s i lo hi mask : ℕ} {ps bs : List ℕ} {g : ℕ → ℕ}
    (h : walk bs.length ps x s lo hi mask = true) (hs : 0 < s)
    (hu : x+s*i ≤ top) (ha : n ≤ x+s*i) (hb : x+s*i ≤ n+7)
    (hz : n ≤ z) (hz' : z ≤ n+7) (he : z%16=8)
    (bounds : x+s*i+7-(n+7) ≤ lo ∧ hi ≤ x+s*i+7-n)
    (rem : pending n z (x+s*i+7) mask g bs) (sub : bs.Sublist ps) (nd : bs.Nodup) :
    reject n = true := by
  induction bs generalizing x s i lo hi mask ps with
  | nil =>
    rw [List.length_nil,walk] at h
    exact sweep_sound h hs hu ha hb hz hz' he rem .slnil
  | cons p bs ih =>
    rw [List.length_cons,walk] at h
    split at h
    · exact sweep_sound h hs hu ha hb hz hz' he rem sub
    obtain ⟨rs,sub',hh⟩ := choice h sub
    obtain ⟨y,hy,hm,hp,hd,rem'⟩ := rem.advance nd (by omega)
    obtain ⟨v,w,k,hw,eq,hc⟩ :=
      propagate hh hs hu ha hb bounds hy.1 hy.2.1 hm hp hd
    have := hy.1
    have := hy.2.1
    rw [eq] at rem' hu ha hb bounds hc
    exact ih hc hw hu ha hb (by omega) rem' sub' (List.nodup_cons.mp nd).2

end Cubic
