import OMAReductions.R_oeis_a280074_R3
import Mathlib

/-!
OEIS A280074 and A034173, length eight.
Sources: https://oeis.org/A280074 and https://oeis.org/A034173
The mixed witness is from the Left to Solve note of 2026-12-12, 10:29 UTC.
The common-signature witness is due to David Wasserman.
These certificates verify the two runs in H1.
https://lefttosolve.com/p/oeis-a280074/agent.txt
-/
namespace RunCertificates
open OMA.R_oeis_a280074_R3
open OMA.S_oeis_a280074 (sd sig leastRunSd A034173)
open ArithmeticFunction

/-- Repeated squaring. The argument k is a bit bound on the exponent. -/
def mp (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, e => let v := mp m a k (e/2)
              (v*v*(if e%2 = 0 then 1 else a)) % m

theorem mp_ok (m a k e : ℕ) (h : e < 2^k) :
    (mp m a k e : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [mp, he, ZMod.natCast_mod]
  | succ k ih =>
    have he : e/2 < 2^k := by rw [pow_succ] at h; omega
    rw [mp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ he, ← pow_add]
    split_ifs with hh
    · rw [Nat.cast_one, mul_one]
      congr 1; omega
    · rw [← pow_succ]
      congr 1; omega

def Part (p a d : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ d → mp p a 96 ((p-1)/q) ≠ 1 % p

theorem combine {p a u v : ℕ} (x : Part p a u) (y : Part p a v) : Part p a (u*v) := by
  intro q hq h
  exact ((hq.dvd_mul).mp h).elim (x q hq) (y q hq)

theorem leaf {p a r : ℕ} (k : ℕ) (hr : r.Prime)
    (h : mp p a 96 ((p-1)/r) ≠ 1 % p) : Part p a (r^k) := by
  intro q hq hqr
  have h' := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqr)
  exact h' ▸ h

theorem lucas (p a : ℕ) (hs : p < 2^96)
    (ha : mp p a 96 (p-1) = 1 % p) (hf : Part p a (p-1)) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← mp_ok p a 96 _ (by omega), ha, ZMod.natCast_mod, Nat.cast_one]
  intro q hq hdiv he
  have ht : (p-1)/q < 2^96 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [← mp_ok p a 96 _ ht, ← Nat.cast_one (R := ZMod p)] at he
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  apply hf q hq hdiv
  unfold Nat.ModEq at h
  change (mp p a 95 ((p-1)/q/2) * mp p a 95 ((p-1)/q/2) * (if (p-1)/q%2 = 0 then 1 else a)) % p % p = 1 % p at h
  rw [Nat.mod_mod] at h
  exact h


/- Lucas certificates for both runs. -/
theorem p2 : Nat.Prime 2 := by norm_num
theorem p3 : Nat.Prime 3 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num
theorem p7 : Nat.Prime 7 := by norm_num
theorem p11 : Nat.Prime 11 := by norm_num
theorem p13 : Nat.Prime 13 := by norm_num
theorem p17 : Nat.Prime 17 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num
theorem p23 : Nat.Prime 23 := by norm_num
theorem p29 : Nat.Prime 29 := by norm_num
theorem p31 : Nat.Prime 31 := by norm_num
theorem p37 : Nat.Prime 37 := by norm_num
theorem p41 : Nat.Prime 41 := by norm_num
theorem p43 : Nat.Prime 43 := by norm_num
theorem p47 : Nat.Prime 47 := by norm_num
theorem p53 : Nat.Prime 53 := by norm_num
theorem p59 : Nat.Prime 59 := by norm_num
theorem p61 : Nat.Prime 61 := by norm_num
theorem p67 : Nat.Prime 67 := by norm_num
theorem p71 : Nat.Prime 71 := by norm_num
theorem p73 : Nat.Prime 73 := by norm_num
theorem p79 : Nat.Prime 79 := by norm_num
theorem p83 : Nat.Prime 83 := by norm_num
theorem p89 : Nat.Prime 89 := by norm_num
theorem p97 : Nat.Prime 97 := by norm_num
theorem p101 : Nat.Prime 101 :=
  lucas 101 2 (by decide) (by decide +kernel)
    (show Part 101 2 (2^2 * (5^2)) from
      (combine (leaf 2 p2 (by decide +kernel)) (leaf 2 p5 (by decide +kernel))))
theorem p103 : Nat.Prime 103 :=
  lucas 103 5 (by decide) (by decide +kernel)
    (show Part 103 5 (2^1 * (3^1 * (17^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p17 (by decide +kernel)))))
theorem p107 : Nat.Prime 107 :=
  lucas 107 2 (by decide) (by decide +kernel)
    (show Part 107 2 (2^1 * (53^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p53 (by decide +kernel))))
theorem p109 : Nat.Prime 109 :=
  lucas 109 6 (by decide) (by decide +kernel)
    (show Part 109 6 (2^2 * (3^3)) from
      (combine (leaf 2 p2 (by decide +kernel)) (leaf 3 p3 (by decide +kernel))))
theorem p127 : Nat.Prime 127 :=
  lucas 127 3 (by decide) (by decide +kernel)
    (show Part 127 3 (2^1 * (3^2 * (7^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (leaf 1 p7 (by decide +kernel)))))
theorem p131 : Nat.Prime 131 :=
  lucas 131 2 (by decide) (by decide +kernel)
    (show Part 131 2 (2^1 * (5^1 * (13^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p13 (by decide +kernel)))))
theorem p139 : Nat.Prime 139 :=
  lucas 139 2 (by decide) (by decide +kernel)
    (show Part 139 2 (2^1 * (3^1 * (23^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p23 (by decide +kernel)))))
theorem p151 : Nat.Prime 151 :=
  lucas 151 6 (by decide) (by decide +kernel)
    (show Part 151 6 (2^1 * (3^1 * (5^2))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 2 p5 (by decide +kernel)))))
theorem p163 : Nat.Prime 163 :=
  lucas 163 2 (by decide) (by decide +kernel)
    (show Part 163 2 (2^1 * (3^4)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 4 p3 (by decide +kernel))))
theorem p179 : Nat.Prime 179 :=
  lucas 179 2 (by decide) (by decide +kernel)
    (show Part 179 2 (2^1 * (89^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p89 (by decide +kernel))))
theorem p181 : Nat.Prime 181 :=
  lucas 181 2 (by decide) (by decide +kernel)
    (show Part 181 2 (2^2 * (3^2 * (5^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (leaf 1 p5 (by decide +kernel)))))
theorem p193 : Nat.Prime 193 :=
  lucas 193 5 (by decide) (by decide +kernel)
    (show Part 193 5 (2^6 * (3^1)) from
      (combine (leaf 6 p2 (by decide +kernel)) (leaf 1 p3 (by decide +kernel))))
theorem p211 : Nat.Prime 211 :=
  lucas 211 2 (by decide) (by decide +kernel)
    (show Part 211 2 (2^1 * (3^1 * (5^1 * (7^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p7 (by decide +kernel))))))
theorem p223 : Nat.Prime 223 :=
  lucas 223 3 (by decide) (by decide +kernel)
    (show Part 223 3 (2^1 * (3^1 * (37^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p37 (by decide +kernel)))))
theorem p229 : Nat.Prime 229 :=
  lucas 229 6 (by decide) (by decide +kernel)
    (show Part 229 6 (2^2 * (3^1 * (19^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p19 (by decide +kernel)))))
theorem p233 : Nat.Prime 233 :=
  lucas 233 3 (by decide) (by decide +kernel)
    (show Part 233 3 (2^3 * (29^1)) from
      (combine (leaf 3 p2 (by decide +kernel)) (leaf 1 p29 (by decide +kernel))))
theorem p239 : Nat.Prime 239 :=
  lucas 239 7 (by decide) (by decide +kernel)
    (show Part 239 7 (2^1 * (7^1 * (17^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (leaf 1 p17 (by decide +kernel)))))
theorem p241 : Nat.Prime 241 :=
  lucas 241 7 (by decide) (by decide +kernel)
    (show Part 241 7 (2^4 * (3^1 * (5^1))) from
      (combine (leaf 4 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p5 (by decide +kernel)))))
theorem p269 : Nat.Prime 269 :=
  lucas 269 2 (by decide) (by decide +kernel)
    (show Part 269 2 (2^2 * (67^1)) from
      (combine (leaf 2 p2 (by decide +kernel)) (leaf 1 p67 (by decide +kernel))))
theorem p337 : Nat.Prime 337 :=
  lucas 337 10 (by decide) (by decide +kernel)
    (show Part 337 10 (2^4 * (3^1 * (7^1))) from
      (combine (leaf 4 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p7 (by decide +kernel)))))
theorem p409 : Nat.Prime 409 :=
  lucas 409 21 (by decide) (by decide +kernel)
    (show Part 409 21 (2^3 * (3^1 * (17^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p17 (by decide +kernel)))))
theorem p433 : Nat.Prime 433 :=
  lucas 433 5 (by decide) (by decide +kernel)
    (show Part 433 5 (2^4 * (3^3)) from
      (combine (leaf 4 p2 (by decide +kernel)) (leaf 3 p3 (by decide +kernel))))
theorem p439 : Nat.Prime 439 :=
  lucas 439 15 (by decide) (by decide +kernel)
    (show Part 439 15 (2^1 * (3^1 * (73^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p73 (by decide +kernel)))))
theorem p607 : Nat.Prime 607 :=
  lucas 607 3 (by decide) (by decide +kernel)
    (show Part 607 3 (2^1 * (3^1 * (101^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p101 (by decide +kernel)))))
theorem p631 : Nat.Prime 631 :=
  lucas 631 3 (by decide) (by decide +kernel)
    (show Part 631 3 (2^1 * (3^2 * (5^1 * (7^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p7 (by decide +kernel))))))
theorem p643 : Nat.Prime 643 :=
  lucas 643 11 (by decide) (by decide +kernel)
    (show Part 643 11 (2^1 * (3^1 * (107^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p107 (by decide +kernel)))))
theorem p647 : Nat.Prime 647 :=
  lucas 647 5 (by decide) (by decide +kernel)
    (show Part 647 5 (2^1 * (17^1 * (19^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (leaf 1 p19 (by decide +kernel)))))
theorem p661 : Nat.Prime 661 :=
  lucas 661 2 (by decide) (by decide +kernel)
    (show Part 661 2 (2^2 * (3^1 * (5^1 * (11^1)))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p11 (by decide +kernel))))))
theorem p673 : Nat.Prime 673 :=
  lucas 673 5 (by decide) (by decide +kernel)
    (show Part 673 5 (2^5 * (3^1 * (7^1))) from
      (combine (leaf 5 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p7 (by decide +kernel)))))
theorem p677 : Nat.Prime 677 :=
  lucas 677 2 (by decide) (by decide +kernel)
    (show Part 677 2 (2^2 * (13^2)) from
      (combine (leaf 2 p2 (by decide +kernel)) (leaf 2 p13 (by decide +kernel))))
theorem p739 : Nat.Prime 739 :=
  lucas 739 3 (by decide) (by decide +kernel)
    (show Part 739 3 (2^1 * (3^2 * (41^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (leaf 1 p41 (by decide +kernel)))))
theorem p743 : Nat.Prime 743 :=
  lucas 743 5 (by decide) (by decide +kernel)
    (show Part 743 5 (2^1 * (7^1 * (53^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (leaf 1 p53 (by decide +kernel)))))
theorem p761 : Nat.Prime 761 :=
  lucas 761 6 (by decide) (by decide +kernel)
    (show Part 761 6 (2^3 * (5^1 * (19^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p19 (by decide +kernel)))))
theorem p787 : Nat.Prime 787 :=
  lucas 787 2 (by decide) (by decide +kernel)
    (show Part 787 2 (2^1 * (3^1 * (131^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p131 (by decide +kernel)))))
theorem p859 : Nat.Prime 859 :=
  lucas 859 2 (by decide) (by decide +kernel)
    (show Part 859 2 (2^1 * (3^1 * (11^1 * (13^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p11 (by decide +kernel)) (leaf 1 p13 (by decide +kernel))))))
theorem p883 : Nat.Prime 883 :=
  lucas 883 2 (by decide) (by decide +kernel)
    (show Part 883 2 (2^1 * (3^2 * (7^2))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (leaf 2 p7 (by decide +kernel)))))
theorem p937 : Nat.Prime 937 :=
  lucas 937 5 (by decide) (by decide +kernel)
    (show Part 937 5 (2^3 * (3^2 * (13^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (leaf 1 p13 (by decide +kernel)))))
theorem p941 : Nat.Prime 941 :=
  lucas 941 2 (by decide) (by decide +kernel)
    (show Part 941 2 (2^2 * (5^1 * (47^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p47 (by decide +kernel)))))
theorem p1009 : Nat.Prime 1009 :=
  lucas 1009 11 (by decide) (by decide +kernel)
    (show Part 1009 11 (2^4 * (3^2 * (7^1))) from
      (combine (leaf 4 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (leaf 1 p7 (by decide +kernel)))))
theorem p1033 : Nat.Prime 1033 :=
  lucas 1033 5 (by decide) (by decide +kernel)
    (show Part 1033 5 (2^3 * (3^1 * (43^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p43 (by decide +kernel)))))
theorem p1123 : Nat.Prime 1123 :=
  lucas 1123 2 (by decide) (by decide +kernel)
    (show Part 1123 2 (2^1 * (3^1 * (11^1 * (17^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p11 (by decide +kernel)) (leaf 1 p17 (by decide +kernel))))))
theorem p1279 : Nat.Prime 1279 :=
  lucas 1279 3 (by decide) (by decide +kernel)
    (show Part 1279 3 (2^1 * (3^2 * (71^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (leaf 1 p71 (by decide +kernel)))))
theorem p1511 : Nat.Prime 1511 :=
  lucas 1511 11 (by decide) (by decide +kernel)
    (show Part 1511 11 (2^1 * (5^1 * (151^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p151 (by decide +kernel)))))
theorem p1559 : Nat.Prime 1559 :=
  lucas 1559 19 (by decide) (by decide +kernel)
    (show Part 1559 19 (2^1 * (19^1 * (41^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p19 (by decide +kernel)) (leaf 1 p41 (by decide +kernel)))))
theorem p1783 : Nat.Prime 1783 :=
  lucas 1783 10 (by decide) (by decide +kernel)
    (show Part 1783 10 (2^1 * (3^4 * (11^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 4 p3 (by decide +kernel)) (leaf 1 p11 (by decide +kernel)))))
theorem p2081 : Nat.Prime 2081 :=
  lucas 2081 3 (by decide) (by decide +kernel)
    (show Part 2081 3 (2^5 * (5^1 * (13^1))) from
      (combine (leaf 5 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p13 (by decide +kernel)))))
theorem p2213 : Nat.Prime 2213 :=
  lucas 2213 2 (by decide) (by decide +kernel)
    (show Part 2213 2 (2^2 * (7^1 * (79^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (leaf 1 p79 (by decide +kernel)))))
theorem p2377 : Nat.Prime 2377 :=
  lucas 2377 5 (by decide) (by decide +kernel)
    (show Part 2377 5 (2^3 * (3^3 * (11^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 3 p3 (by decide +kernel)) (leaf 1 p11 (by decide +kernel)))))
theorem p2549 : Nat.Prime 2549 :=
  lucas 2549 2 (by decide) (by decide +kernel)
    (show Part 2549 2 (2^2 * (7^2 * (13^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 2 p7 (by decide +kernel)) (leaf 1 p13 (by decide +kernel)))))
theorem p2689 : Nat.Prime 2689 :=
  lucas 2689 19 (by decide) (by decide +kernel)
    (show Part 2689 19 (2^7 * (3^1 * (7^1))) from
      (combine (leaf 7 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p7 (by decide +kernel)))))
theorem p2693 : Nat.Prime 2693 :=
  lucas 2693 2 (by decide) (by decide +kernel)
    (show Part 2693 2 (2^2 * (673^1)) from
      (combine (leaf 2 p2 (by decide +kernel)) (leaf 1 p673 (by decide +kernel))))
theorem p2971 : Nat.Prime 2971 :=
  lucas 2971 10 (by decide) (by decide +kernel)
    (show Part 2971 10 (2^1 * (3^3 * (5^1 * (11^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 3 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p11 (by decide +kernel))))))
theorem p3023 : Nat.Prime 3023 :=
  lucas 3023 5 (by decide) (by decide +kernel)
    (show Part 3023 5 (2^1 * (1511^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p1511 (by decide +kernel))))
theorem p3119 : Nat.Prime 3119 :=
  lucas 3119 7 (by decide) (by decide +kernel)
    (show Part 3119 7 (2^1 * (1559^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p1559 (by decide +kernel))))
theorem p3767 : Nat.Prime 3767 :=
  lucas 3767 5 (by decide) (by decide +kernel)
    (show Part 3767 5 (2^1 * (7^1 * (269^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (leaf 1 p269 (by decide +kernel)))))
theorem p3797 : Nat.Prime 3797 :=
  lucas 3797 2 (by decide) (by decide +kernel)
    (show Part 3797 2 (2^2 * (13^1 * (73^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (leaf 1 p73 (by decide +kernel)))))
theorem p4051 : Nat.Prime 4051 :=
  lucas 4051 10 (by decide) (by decide +kernel)
    (show Part 4051 10 (2^1 * (3^4 * (5^2))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 4 p3 (by decide +kernel)) (leaf 2 p5 (by decide +kernel)))))
theorem p4391 : Nat.Prime 4391 :=
  lucas 4391 14 (by decide) (by decide +kernel)
    (show Part 4391 14 (2^1 * (5^1 * (439^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p439 (by decide +kernel)))))
theorem p4723 : Nat.Prime 4723 :=
  lucas 4723 2 (by decide) (by decide +kernel)
    (show Part 4723 2 (2^1 * (3^1 * (787^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p787 (by decide +kernel)))))
theorem p5077 : Nat.Prime 5077 :=
  lucas 5077 2 (by decide) (by decide +kernel)
    (show Part 5077 2 (2^2 * (3^3 * (47^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 3 p3 (by decide +kernel)) (leaf 1 p47 (by decide +kernel)))))
theorem p5081 : Nat.Prime 5081 :=
  lucas 5081 3 (by decide) (by decide +kernel)
    (show Part 5081 3 (2^3 * (5^1 * (127^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p127 (by decide +kernel)))))
theorem p6047 : Nat.Prime 6047 :=
  lucas 6047 5 (by decide) (by decide +kernel)
    (show Part 6047 5 (2^1 * (3023^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p3023 (by decide +kernel))))
theorem p6871 : Nat.Prime 6871 :=
  lucas 6871 3 (by decide) (by decide +kernel)
    (show Part 6871 3 (2^1 * (3^1 * (5^1 * (229^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p229 (by decide +kernel))))))
theorem p7211 : Nat.Prime 7211 :=
  lucas 7211 2 (by decide) (by decide +kernel)
    (show Part 7211 2 (2^1 * (5^1 * (7^1 * (103^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (leaf 1 p103 (by decide +kernel))))))
theorem p9371 : Nat.Prime 9371 :=
  lucas 9371 2 (by decide) (by decide +kernel)
    (show Part 9371 2 (2^1 * (5^1 * (937^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p937 (by decide +kernel)))))
theorem p9437 : Nat.Prime 9437 :=
  lucas 9437 2 (by decide) (by decide +kernel)
    (show Part 9437 2 (2^2 * (7^1 * (337^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (leaf 1 p337 (by decide +kernel)))))
theorem p9787 : Nat.Prime 9787 :=
  lucas 9787 3 (by decide) (by decide +kernel)
    (show Part 9787 3 (2^1 * (3^1 * (7^1 * (233^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (leaf 1 p233 (by decide +kernel))))))
theorem p15679 : Nat.Prime 15679 :=
  lucas 15679 11 (by decide) (by decide +kernel)
    (show Part 15679 11 (2^1 * (3^2 * (13^1 * (67^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (leaf 1 p67 (by decide +kernel))))))
theorem p17737 : Nat.Prime 17737 :=
  lucas 17737 7 (by decide) (by decide +kernel)
    (show Part 17737 7 (2^3 * (3^1 * (739^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p739 (by decide +kernel)))))
theorem p18427 : Nat.Prime 18427 :=
  lucas 18427 2 (by decide) (by decide +kernel)
    (show Part 18427 2 (2^1 * (3^1 * (37^1 * (83^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p37 (by decide +kernel)) (leaf 1 p83 (by decide +kernel))))))
theorem p18743 : Nat.Prime 18743 :=
  lucas 18743 5 (by decide) (by decide +kernel)
    (show Part 18743 5 (2^1 * (9371^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p9371 (by decide +kernel))))
theorem p19009 : Nat.Prime 19009 :=
  lucas 19009 23 (by decide) (by decide +kernel)
    (show Part 19009 23 (2^6 * (3^3 * (11^1))) from
      (combine (leaf 6 p2 (by decide +kernel)) (combine (leaf 3 p3 (by decide +kernel)) (leaf 1 p11 (by decide +kernel)))))
theorem p20393 : Nat.Prime 20393 :=
  lucas 20393 3 (by decide) (by decide +kernel)
    (show Part 20393 3 (2^3 * (2549^1)) from
      (combine (leaf 3 p2 (by decide +kernel)) (leaf 1 p2549 (by decide +kernel))))
theorem p26891 : Nat.Prime 26891 :=
  lucas 26891 6 (by decide) (by decide +kernel)
    (show Part 26891 6 (2^1 * (5^1 * (2689^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p2689 (by decide +kernel)))))
theorem p28559 : Nat.Prime 28559 :=
  lucas 28559 11 (by decide) (by decide +kernel)
    (show Part 28559 11 (2^1 * (109^1 * (131^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p109 (by decide +kernel)) (leaf 1 p131 (by decide +kernel)))))
theorem p30109 : Nat.Prime 30109 :=
  lucas 30109 2 (by decide) (by decide +kernel)
    (show Part 30109 2 (2^2 * (3^1 * (13^1 * (193^1)))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (leaf 1 p193 (by decide +kernel))))))
theorem p40787 : Nat.Prime 40787 :=
  lucas 40787 2 (by decide) (by decide +kernel)
    (show Part 40787 2 (2^1 * (20393^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p20393 (by decide +kernel))))
theorem p42379 : Nat.Prime 42379 :=
  lucas 42379 2 (by decide) (by decide +kernel)
    (show Part 42379 2 (2^1 * (3^1 * (7^1 * (1009^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (leaf 1 p1009 (by decide +kernel))))))
theorem p53783 : Nat.Prime 53783 :=
  lucas 53783 5 (by decide) (by decide +kernel)
    (show Part 53783 5 (2^1 * (26891^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p26891 (by decide +kernel))))
theorem p57119 : Nat.Prime 57119 :=
  lucas 57119 19 (by decide) (by decide +kernel)
    (show Part 57119 19 (2^1 * (28559^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p28559 (by decide +kernel))))
theorem p59779 : Nat.Prime 59779 :=
  lucas 59779 10 (by decide) (by decide +kernel)
    (show Part 59779 10 (2^1 * (3^6 * (41^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 6 p3 (by decide +kernel)) (leaf 1 p41 (by decide +kernel)))))
theorem p64567 : Nat.Prime 64567 :=
  lucas 64567 3 (by decide) (by decide +kernel)
    (show Part 64567 3 (2^1 * (3^2 * (17^1 * (211^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (leaf 1 p211 (by decide +kernel))))))
theorem p66593 : Nat.Prime 66593 :=
  lucas 66593 3 (by decide) (by decide +kernel)
    (show Part 66593 3 (2^5 * (2081^1)) from
      (combine (leaf 5 p2 (by decide +kernel)) (leaf 1 p2081 (by decide +kernel))))
theorem p68711 : Nat.Prime 68711 :=
  lucas 68711 11 (by decide) (by decide +kernel)
    (show Part 68711 11 (2^1 * (5^1 * (6871^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p6871 (by decide +kernel)))))
theorem p80599 : Nat.Prime 80599 :=
  lucas 80599 3 (by decide) (by decide +kernel)
    (show Part 80599 3 (2^1 * (3^1 * (7^1 * (19^1 * (101^1))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (combine (leaf 1 p19 (by decide +kernel)) (leaf 1 p101 (by decide +kernel)))))))
theorem p86861 : Nat.Prime 86861 :=
  lucas 86861 2 (by decide) (by decide +kernel)
    (show Part 86861 2 (2^2 * (5^1 * (43^1 * (101^1)))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p43 (by decide +kernel)) (leaf 1 p101 (by decide +kernel))))))
theorem p97373 : Nat.Prime 97373 :=
  lucas 97373 2 (by decide) (by decide +kernel)
    (show Part 97373 2 (2^2 * (11^1 * (2213^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p11 (by decide +kernel)) (leaf 1 p2213 (by decide +kernel)))))
theorem p104801 : Nat.Prime 104801 :=
  lucas 104801 13 (by decide) (by decide +kernel)
    (show Part 104801 13 (2^5 * (5^2 * (131^1))) from
      (combine (leaf 5 p2 (by decide +kernel)) (combine (leaf 2 p5 (by decide +kernel)) (leaf 1 p131 (by decide +kernel)))))
theorem p117679 : Nat.Prime 117679 :=
  lucas 117679 3 (by decide) (by decide +kernel)
    (show Part 117679 3 (2^1 * (3^1 * (11^1 * (1783^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p11 (by decide +kernel)) (leaf 1 p1783 (by decide +kernel))))))
theorem p123007 : Nat.Prime 123007 :=
  lucas 123007 3 (by decide) (by decide +kernel)
    (show Part 123007 3 (2^1 * (3^1 * (13^1 * (19^1 * (83^1))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (combine (leaf 1 p19 (by decide +kernel)) (leaf 1 p83 (by decide +kernel)))))))
theorem p147029 : Nat.Prime 147029 :=
  lucas 147029 2 (by decide) (by decide +kernel)
    (show Part 147029 2 (2^2 * (7^1 * (59^1 * (89^1)))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (combine (leaf 1 p59 (by decide +kernel)) (leaf 1 p89 (by decide +kernel))))))
theorem p149323 : Nat.Prime 149323 :=
  lucas 149323 2 (by decide) (by decide +kernel)
    (show Part 149323 2 (2^1 * (3^1 * (41^1 * (607^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p41 (by decide +kernel)) (leaf 1 p607 (by decide +kernel))))))
theorem p153059 : Nat.Prime 153059 :=
  lucas 153059 2 (by decide) (by decide +kernel)
    (show Part 153059 2 (2^1 * (103^1 * (743^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p103 (by decide +kernel)) (leaf 1 p743 (by decide +kernel)))))
theorem p155891 : Nat.Prime 155891 :=
  lucas 155891 6 (by decide) (by decide +kernel)
    (show Part 155891 6 (2^1 * (5^1 * (7^1 * (17^1 * (131^1))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (leaf 1 p131 (by decide +kernel)))))))
theorem p172619 : Nat.Prime 172619 :=
  lucas 172619 2 (by decide) (by decide +kernel)
    (show Part 172619 2 (2^1 * (17^1 * (5077^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (leaf 1 p5077 (by decide +kernel)))))
theorem p184271 : Nat.Prime 184271 :=
  lucas 184271 19 (by decide) (by decide +kernel)
    (show Part 184271 19 (2^1 * (5^1 * (18427^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p18427 (by decide +kernel)))))
theorem p245521 : Nat.Prime 245521 :=
  lucas 245521 14 (by decide) (by decide +kernel)
    (show Part 245521 14 (2^4 * (3^2 * (5^1 * (11^1 * (31^1))))) from
      (combine (leaf 4 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p11 (by decide +kernel)) (leaf 1 p31 (by decide +kernel)))))))
theorem p298589 : Nat.Prime 298589 :=
  lucas 298589 2 (by decide) (by decide +kernel)
    (show Part 298589 2 (2^2 * (17^1 * (4391^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (leaf 1 p4391 (by decide +kernel)))))
theorem p328511 : Nat.Prime 328511 :=
  lucas 328511 17 (by decide) (by decide +kernel)
    (show Part 328511 17 (2^1 * (5^1 * (7^1 * (13^1 * (19^2))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (leaf 2 p19 (by decide +kernel)))))))
theorem p411709 : Nat.Prime 411709 :=
  lucas 411709 2 (by decide) (by decide +kernel)
    (show Part 411709 2 (2^2 * (3^1 * (11^1 * (3119^1)))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p11 (by decide +kernel)) (leaf 1 p3119 (by decide +kernel))))))
theorem p508549 : Nat.Prime 508549 :=
  lucas 508549 2 (by decide) (by decide +kernel)
    (show Part 508549 2 (2^2 * (3^1 * (42379^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p42379 (by decide +kernel)))))
theorem p645397 : Nat.Prime 645397 :=
  lucas 645397 2 (by decide) (by decide +kernel)
    (show Part 645397 2 (2^2 * (3^1 * (53783^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p53783 (by decide +kernel)))))
theorem p711829 : Nat.Prime 711829 :=
  lucas 711829 7 (by decide) (by decide +kernel)
    (show Part 711829 7 (2^2 * (3^4 * (13^3))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 4 p3 (by decide +kernel)) (leaf 3 p13 (by decide +kernel)))))
theorem p1112731 : Nat.Prime 1112731 :=
  lucas 1112731 7 (by decide) (by decide +kernel)
    (show Part 1112731 7 (2^1 * (3^1 * (5^1 * (29^1 * (1279^1))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p29 (by decide +kernel)) (leaf 1 p1279 (by decide +kernel)))))))
theorem p1162067 : Nat.Prime 1162067 :=
  lucas 1162067 2 (by decide) (by decide +kernel)
    (show Part 1162067 2 (2^1 * (31^1 * (18743^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p31 (by decide +kernel)) (leaf 1 p18743 (by decide +kernel)))))
theorem p1216087 : Nat.Prime 1216087 :=
  lucas 1216087 3 (by decide) (by decide +kernel)
    (show Part 1216087 3 (2^1 * (3^1 * (29^2 * (241^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 2 p29 (by decide +kernel)) (leaf 1 p241 (by decide +kernel))))))
theorem p2595149 : Nat.Prime 2595149 :=
  lucas 2595149 2 (by decide) (by decide +kernel)
    (show Part 2595149 2 (2^2 * (643^1 * (1009^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p643 (by decide +kernel)) (leaf 1 p1009 (by decide +kernel)))))
theorem p2818657 : Nat.Prime 2818657 :=
  lucas 2818657 5 (by decide) (by decide +kernel)
    (show Part 2818657 5 (2^5 * (3^2 * (9787^1))) from
      (combine (leaf 5 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (leaf 1 p9787 (by decide +kernel)))))
theorem p3969377 : Nat.Prime 3969377 :=
  lucas 3969377 3 (by decide) (by decide +kernel)
    (show Part 3969377 3 (2^5 * (163^1 * (761^1))) from
      (combine (leaf 5 p2 (by decide +kernel)) (combine (leaf 1 p163 (by decide +kernel)) (leaf 1 p761 (by decide +kernel)))))
theorem p4221407 : Nat.Prime 4221407 :=
  lucas 4221407 7 (by decide) (by decide +kernel)
    (show Part 4221407 7 (2^1 * (7^1 * (17^1 * (17737^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (leaf 1 p17737 (by decide +kernel))))))
theorem p7584461 : Nat.Prime 7584461 :=
  lucas 7584461 2 (by decide) (by decide +kernel)
    (show Part 7584461 2 (2^2 * (5^1 * (13^1 * (31^1 * (941^1))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (combine (leaf 1 p31 (by decide +kernel)) (leaf 1 p941 (by decide +kernel)))))))
theorem p14916833 : Nat.Prime 14916833 :=
  lucas 14916833 3 (by decide) (by decide +kernel)
    (show Part 14916833 3 (2^5 * (7^1 * (66593^1))) from
      (combine (leaf 5 p2 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (leaf 1 p66593 (by decide +kernel)))))
theorem p17952377 : Nat.Prime 17952377 :=
  lucas 17952377 3 (by decide) (by decide +kernel)
    (show Part 17952377 3 (2^3 * (13^1 * (172619^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (leaf 1 p172619 (by decide +kernel)))))
theorem p23887121 : Nat.Prime 23887121 :=
  lucas 23887121 3 (by decide) (by decide +kernel)
    (show Part 23887121 3 (2^4 * (5^1 * (298589^1))) from
      (combine (leaf 4 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (leaf 1 p298589 (by decide +kernel)))))
theorem p35524529 : Nat.Prime 35524529 :=
  lucas 35524529 3 (by decide) (by decide +kernel)
    (show Part 35524529 3 (2^4 * (13^1 * (19^1 * (89^1 * (101^1))))) from
      (combine (leaf 4 p2 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (combine (leaf 1 p19 (by decide +kernel)) (combine (leaf 1 p89 (by decide +kernel)) (leaf 1 p101 (by decide +kernel)))))))
theorem p109756583 : Nat.Prime 109756583 :=
  lucas 109756583 5 (by decide) (by decide +kernel)
    (show Part 109756583 5 (2^1 * (13^1 * (4221407^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (leaf 1 p4221407 (by decide +kernel)))))
theorem p153581513 : Nat.Prime 153581513 :=
  lucas 153581513 3 (by decide) (by decide +kernel)
    (show Part 153581513 3 (2^3 * (7^1 * (677^1 * (4051^1)))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (combine (leaf 1 p677 (by decide +kernel)) (leaf 1 p4051 (by decide +kernel))))))
theorem p203945453 : Nat.Prime 203945453 :=
  lucas 203945453 2 (by decide) (by decide +kernel)
    (show Part 203945453 2 (2^2 * (79^1 * (645397^1))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p79 (by decide +kernel)) (leaf 1 p645397 (by decide +kernel)))))
theorem p391685257 : Nat.Prime 391685257 :=
  lucas 391685257 7 (by decide) (by decide +kernel)
    (show Part 391685257 7 (2^3 * (3^2 * (37^1 * (147029^1)))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (combine (leaf 1 p37 (by decide +kernel)) (leaf 1 p147029 (by decide +kernel))))))
theorem p462911243 : Nat.Prime 462911243 :=
  lucas 462911243 2 (by decide) (by decide +kernel)
    (show Part 462911243 2 (2^1 * (2377^1 * (97373^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p2377 (by decide +kernel)) (leaf 1 p97373 (by decide +kernel)))))
theorem p506822249 : Nat.Prime 506822249 :=
  lucas 506822249 3 (by decide) (by decide +kernel)
    (show Part 506822249 3 (2^3 * (89^1 * (711829^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p89 (by decide +kernel)) (leaf 1 p711829 (by decide +kernel)))))
theorem p527437279 : Nat.Prime 527437279 :=
  lucas 527437279 3 (by decide) (by decide +kernel)
    (show Part 527437279 3 (2^1 * (3^3 * (83^1 * (117679^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 3 p3 (by decide +kernel)) (combine (leaf 1 p83 (by decide +kernel)) (leaf 1 p117679 (by decide +kernel))))))
theorem p896854733 : Nat.Prime 896854733 :=
  lucas 896854733 2 (by decide) (by decide +kernel)
    (show Part 896854733 2 (2^2 * (23^1 * (1033^1 * (9437^1)))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p23 (by decide +kernel)) (combine (leaf 1 p1033 (by decide +kernel)) (leaf 1 p9437 (by decide +kernel))))))
theorem p1392629621 : Nat.Prime 1392629621 :=
  lucas 1392629621 2 (by decide) (by decide +kernel)
    (show Part 1392629621 2 (2^2 * (5^1 * (163^1 * (631^1 * (677^1))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p163 (by decide +kernel)) (combine (leaf 1 p631 (by decide +kernel)) (leaf 1 p677 (by decide +kernel)))))))
theorem p1706946457 : Nat.Prime 1706946457 :=
  lucas 1706946457 7 (by decide) (by decide +kernel)
    (show Part 1706946457 7 (2^3 * (3^1 * (37^1 * (647^1 * (2971^1))))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p37 (by decide +kernel)) (combine (leaf 1 p647 (by decide +kernel)) (leaf 1 p2971 (by decide +kernel)))))))
theorem p2238407971 : Nat.Prime 2238407971 :=
  lucas 2238407971 2 (by decide) (by decide +kernel)
    (show Part 2238407971 2 (2^1 * (3^1 * (5^1 * (859^1 * (86861^1))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p859 (by decide +kernel)) (leaf 1 p86861 (by decide +kernel)))))))
theorem p3405725467 : Nat.Prime 3405725467 :=
  lucas 3405725467 5 (by decide) (by decide +kernel)
    (show Part 3405725467 5 (2^1 * (3^1 * (11^1 * (13^1 * (3969377^1))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p11 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (leaf 1 p3969377 (by decide +kernel)))))))
theorem p3757775753 : Nat.Prime 3757775753 :=
  lucas 3757775753 3 (by decide) (by decide +kernel)
    (show Part 3757775753 3 (2^3 * (181^1 * (2595149^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p181 (by decide +kernel)) (leaf 1 p2595149 (by decide +kernel)))))
theorem p19977410933 : Nat.Prime 19977410933 :=
  lucas 19977410933 2 (by decide) (by decide +kernel)
    (show Part 19977410933 2 (2^2 * (23^1 * (661^1 * (328511^1)))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p23 (by decide +kernel)) (combine (leaf 1 p661 (by decide +kernel)) (leaf 1 p328511 (by decide +kernel))))))
theorem p23419499273 : Nat.Prime 23419499273 :=
  lucas 23419499273 3 (by decide) (by decide +kernel)
    (show Part 23419499273 3 (2^3 * (13^1 * (3767^1 * (59779^1)))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (combine (leaf 1 p3767 (by decide +kernel)) (leaf 1 p59779 (by decide +kernel))))))
theorem p115809964541 : Nat.Prime 115809964541 :=
  lucas 115809964541 3 (by decide) (by decide +kernel)
    (show Part 115809964541 3 (2^2 * (5^1 * (163^1 * (35524529^1)))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p163 (by decide +kernel)) (leaf 1 p35524529 (by decide +kernel))))))
theorem p119864465599 : Nat.Prime 119864465599 :=
  lucas 119864465599 6 (by decide) (by decide +kernel)
    (show Part 119864465599 6 (2^1 * (3^1 * (19977410933^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (leaf 1 p19977410933 (by decide +kernel)))))
theorem p147332974279 : Nat.Prime 147332974279 :=
  lucas 147332974279 3 (by decide) (by decide +kernel)
    (show Part 147332974279 3 (2^1 * (3^1 * (7^1 * (103^1 * (4723^1 * (7211^1)))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p7 (by decide +kernel)) (combine (leaf 1 p103 (by decide +kernel)) (combine (leaf 1 p4723 (by decide +kernel)) (leaf 1 p7211 (by decide +kernel))))))))
theorem p271381738129 : Nat.Prime 271381738129 :=
  lucas 271381738129 7 (by decide) (by decide +kernel)
    (show Part 271381738129 7 (2^4 * (3^1 * (5081^1 * (1112731^1)))) from
      (combine (leaf 4 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p5081 (by decide +kernel)) (leaf 1 p1112731 (by decide +kernel))))))
theorem p403862590091 : Nat.Prime 403862590091 :=
  lucas 403862590091 2 (by decide) (by decide +kernel)
    (show Part 403862590091 2 (2^1 * (5^1 * (29^1 * (1392629621^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p29 (by decide +kernel)) (leaf 1 p1392629621 (by decide +kernel))))))
theorem p807725180183 : Nat.Prime 807725180183 :=
  lucas 807725180183 5 (by decide) (by decide +kernel)
    (show Part 807725180183 5 (2^1 * (403862590091^1)) from
      (combine (leaf 1 p2 (by decide +kernel)) (leaf 1 p403862590091 (by decide +kernel))))
theorem p11859085430359 : Nat.Prime 11859085430359 :=
  lucas 11859085430359 3 (by decide) (by decide +kernel)
    (show Part 11859085430359 3 (2^1 * (3^1 * (883^1 * (2238407971^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p883 (by decide +kernel)) (leaf 1 p2238407971 (by decide +kernel))))))
theorem p12965301736553 : Nat.Prime 12965301736553 :=
  lucas 12965301736553 3 (by decide) (by decide +kernel)
    (show Part 12965301736553 3 (2^3 * (11^1 * (147332974279^1))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p11 (by decide +kernel)) (leaf 1 p147332974279 (by decide +kernel)))))
theorem p24295542994859 : Nat.Prime 24295542994859 :=
  lucas 24295542994859 2 (by decide) (by decide +kernel)
    (show Part 24295542994859 2 (2^1 * (508549^1 * (23887121^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p508549 (by decide +kernel)) (leaf 1 p23887121 (by decide +kernel)))))
theorem p70448510324021 : Nat.Prime 70448510324021 :=
  lucas 70448510324021 2 (by decide) (by decide +kernel)
    (show Part 70448510324021 2 (2^2 * (5^1 * (17^1 * (23^2 * (391685257^1))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (combine (leaf 2 p23 (by decide +kernel)) (leaf 1 p391685257 (by decide +kernel)))))))
theorem p107822378896759 : Nat.Prime 107822378896759 :=
  lucas 107822378896759 13 (by decide) (by decide +kernel)
    (show Part 107822378896759 13 (2^1 * (3^2 * (53^1 * (223^1 * (506822249^1))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 2 p3 (by decide +kernel)) (combine (leaf 1 p53 (by decide +kernel)) (combine (leaf 1 p223 (by decide +kernel)) (leaf 1 p506822249 (by decide +kernel)))))))
theorem p123482560884923 : Nat.Prime 123482560884923 :=
  lucas 123482560884923 2 (by decide) (by decide +kernel)
    (show Part 123482560884923 2 (2^1 * (19^1 * (61^1 * (101^1 * (527437279^1))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p19 (by decide +kernel)) (combine (leaf 1 p61 (by decide +kernel)) (combine (leaf 1 p101 (by decide +kernel)) (leaf 1 p527437279 (by decide +kernel)))))))
theorem p403208904632207 : Nat.Prime 403208904632207 :=
  lucas 403208904632207 5 (by decide) (by decide +kernel)
    (show Part 403208904632207 5 (2^1 * (17^1 * (11859085430359^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (leaf 1 p11859085430359 (by decide +kernel)))))
theorem p461595969636829 : Nat.Prime 461595969636829 :=
  lucas 461595969636829 10 (by decide) (by decide +kernel)
    (show Part 461595969636829 10 (2^2 * (3^1 * (13^1 * (17^1 * (53^1 * (433^1 * (7584461^1))))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (combine (leaf 1 p53 (by decide +kernel)) (combine (leaf 1 p433 (by decide +kernel)) (leaf 1 p7584461 (by decide +kernel)))))))))
theorem p1301728096405141 : Nat.Prime 1301728096405141 :=
  lucas 1301728096405141 2 (by decide) (by decide +kernel)
    (show Part 1301728096405141 2 (2^2 * (3^1 * (5^1 * (181^1 * (119864465599^1))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p181 (by decide +kernel)) (leaf 1 p119864465599 (by decide +kernel)))))))
theorem p1426155140304541 : Nat.Prime 1426155140304541 :=
  lucas 1426155140304541 6 (by decide) (by decide +kernel)
    (show Part 1426155140304541 6 (2^2 * (3^3 * (5^1 * (131^1 * (1123^1 * (17952377^1)))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 3 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p131 (by decide +kernel)) (combine (leaf 1 p1123 (by decide +kernel)) (leaf 1 p17952377 (by decide +kernel))))))))
theorem p4323598552164119 : Nat.Prime 4323598552164119 :=
  lucas 4323598552164119 7 (by decide) (by decide +kernel)
    (show Part 4323598552164119 7 (2^1 * (23^1 * (104801^1 * (896854733^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p23 (by decide +kernel)) (combine (leaf 1 p104801 (by decide +kernel)) (leaf 1 p896854733 (by decide +kernel))))))
theorem p134748144082420369 : Nat.Prime 134748144082420369 :=
  lucas 134748144082420369 11 (by decide) (by decide +kernel)
    (show Part 134748144082420369 11 (2^4 * (3^1 * (53^2 * (73^1 * (89^1 * (2693^1 * (57119^1))))))) from
      (combine (leaf 4 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 2 p53 (by decide +kernel)) (combine (leaf 1 p73 (by decide +kernel)) (combine (leaf 1 p89 (by decide +kernel)) (combine (leaf 1 p2693 (by decide +kernel)) (leaf 1 p57119 (by decide +kernel)))))))))
theorem p158686891875729521 : Nat.Prime 158686891875729521 :=
  lucas 158686891875729521 3 (by decide) (by decide +kernel)
    (show Part 158686891875729521 3 (2^4 * (5^1 * (1162067^1 * (1706946457^1)))) from
      (combine (leaf 4 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p1162067 (by decide +kernel)) (leaf 1 p1706946457 (by decide +kernel))))))
theorem p166320019116203191 : Nat.Prime 166320019116203191 :=
  lucas 166320019116203191 6 (by decide) (by decide +kernel)
    (show Part 166320019116203191 6 (2^1 * (3^1 * (5^1 * (7^2 * (30109^1 * (3757775753^1)))))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 2 p7 (by decide +kernel)) (combine (leaf 1 p30109 (by decide +kernel)) (leaf 1 p3757775753 (by decide +kernel))))))))
theorem p440993529687744311 : Nat.Prime 440993529687744311 :=
  lucas 440993529687744311 11 (by decide) (by decide +kernel)
    (show Part 440993529687744311 11 (2^1 * (5^1 * (409^1 * (107822378896759^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p409 (by decide +kernel)) (leaf 1 p107822378896759 (by decide +kernel))))))
theorem p711411321274834021 : Nat.Prime 711411321274834021 :=
  lucas 711411321274834021 2 (by decide) (by decide +kernel)
    (show Part 711411321274834021 2 (2^2 * (3^1 * (5^1 * (139^1 * (184271^1 * (462911243^1)))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p139 (by decide +kernel)) (combine (leaf 1 p184271 (by decide +kernel)) (leaf 1 p462911243 (by decide +kernel))))))))
theorem p39301264467309452921 : Nat.Prime 39301264467309452921 :=
  lucas 39301264467309452921 3 (by decide) (by decide +kernel)
    (show Part 39301264467309452921 3 (2^3 * (5^1 * (13^1 * (17^1 * (15679^1 * (19009^1 * (14916833^1))))))) from
      (combine (leaf 3 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p13 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (combine (leaf 1 p15679 (by decide +kernel)) (combine (leaf 1 p19009 (by decide +kernel)) (leaf 1 p14916833 (by decide +kernel)))))))))
theorem p48239835581506492103 : Nat.Prime 48239835581506492103 :=
  lucas 48239835581506492103 5 (by decide) (by decide +kernel)
    (show Part 48239835581506492103 5 (2^1 * (179^1 * (134748144082420369^1))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p179 (by decide +kernel)) (leaf 1 p134748144082420369 (by decide +kernel)))))
theorem p252773934201960286859 : Nat.Prime 252773934201960286859 :=
  lucas 252773934201960286859 2 (by decide) (by decide +kernel)
    (show Part 252773934201960286859 2 (2^1 * (239^1 * (40787^1 * (12965301736553^1)))) from
      (combine (leaf 1 p2 (by decide +kernel)) (combine (leaf 1 p239 (by decide +kernel)) (combine (leaf 1 p40787 (by decide +kernel)) (leaf 1 p12965301736553 (by decide +kernel))))))
theorem p27756614014258541750869 : Nat.Prime 27756614014258541750869 :=
  lucas 27756614014258541750869 2 (by decide) (by decide +kernel)
    (show Part 27756614014258541750869 2 (2^2 * (3^1 * (29^1 * (3405725467^1 * (23419499273^1))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p3 (by decide +kernel)) (combine (leaf 1 p29 (by decide +kernel)) (combine (leaf 1 p3405725467 (by decide +kernel)) (leaf 1 p23419499273 (by decide +kernel)))))))
theorem p86620139182098209087022941 : Nat.Prime 86620139182098209087022941 :=
  lucas 86620139182098209087022941 2 (by decide) (by decide +kernel)
    (show Part 86620139182098209087022941 2 (2^2 * (5^1 * (149323^1 * (411709^1 * (70448510324021^1))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p149323 (by decide +kernel)) (combine (leaf 1 p411709 (by decide +kernel)) (leaf 1 p70448510324021 (by decide +kernel)))))))
theorem p2159809635079173793353197621 : Nat.Prime 2159809635079173793353197621 :=
  lucas 2159809635079173793353197621 2 (by decide) (by decide +kernel)
    (show Part 2159809635079173793353197621 2 (2^2 * (5^1 * (17^1 * (19^1 * (47^1 * (181^1 * (39301264467309452921^1))))))) from
      (combine (leaf 2 p2 (by decide +kernel)) (combine (leaf 1 p5 (by decide +kernel)) (combine (leaf 1 p17 (by decide +kernel)) (combine (leaf 1 p19 (by decide +kernel)) (combine (leaf 1 p47 (by decide +kernel)) (combine (leaf 1 p181 (by decide +kernel)) (leaf 1 p39301264467309452921 (by decide +kernel)))))))))


theorem sig_mul {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hc : u.Coprime v) :
    sig (u*v) = sig u + sig v := by
  unfold sig
  rw [Nat.primeFactors_mul hu hv, ← Finset.disjUnion_eq_union _ _ hc.disjoint_primeFactors,
      Finset.disjUnion_val, Multiset.map_add, Nat.factorization_mul hu hv]
  congr 1
  · refine Multiset.map_congr rfl ?_
    intro p hp
    have h : ¬p ∣ v := fun h => Finset.disjoint_left.mp hc.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,h,hv⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd h]
  · refine Multiset.map_congr rfl ?_
    intro p hp
    have h : ¬p ∣ u := fun h => Finset.disjoint_left.mp hc.disjoint_primeFactors
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,h,hu⟩) hp
    simp [Nat.factorization_eq_zero_of_not_dvd h]

theorem sd_mul {u v : ℕ} (hc : u.Coprime v) : sd (u*v) = sd u * sd v := by
  have he (n : ℕ) : sd n = (zeta * sigma 0) n := by
    simp only [sd, zeta_mul_apply, sigma_zero_apply]
  rw [he, he, he]
  exact (isMultiplicative_zeta.mul isMultiplicative_sigma).map_mul_of_coprime hc

def Record (n : ℕ) (s : Multiset ℕ) (d : ℕ) : Prop :=
  n ≠ 0 ∧ sig n = s ∧ sd n = d

def triangle : ℕ → ℕ
  | 0 => 1
  | k+1 => triangle k + (k+2)

theorem single {p : ℕ} (e : ℕ) (hp : p.Prime) (he : e ≠ 0) :
    Record (p^e) {e} (triangle e) := by
  refine ⟨pow_ne_zero _ hp.ne_zero, ?_, ?_⟩
  · simp [sig, Nat.primeFactors_prime_pow he hp, hp.factorization_pow]
  · unfold sd
    rw [Nat.sum_divisors_prime_pow hp]
    simp only [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
    clear he
    induction e with
    | zero => simp [triangle]
    | succ e ih => rw [Finset.sum_range_succ, ih, triangle]

theorem joinRec {u v a b : ℕ} {s t : Multiset ℕ} (x : Record u s a) (y : Record v t b)
    (hc : u.Coprime v) : Record (u*v) (s+t) (a*b) :=
  ⟨mul_ne_zero x.1 y.1, by rw [sig_mul x.1 y.1 hc,x.2.1,y.2.1],
    by rw [sd_mul hc,x.2.2,y.2.2]⟩

def X : ℕ := 15629706728408103441368
def Y : ℕ := 108111092880293127811946663766147737122

theorem row0 : sd (X + 0) = 270 :=
  (joinRec (single 3 p2 (by decide))
      (joinRec (single 1 p68711 (by decide))
      (joinRec (single 1 p245521 (by decide))
      (single 1 p115809964541 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.2

theorem row1 : sd (X + 1) = 270 :=
  (joinRec (single 3 p7 (by decide))
      (joinRec (single 1 p3 (by decide))
      (joinRec (single 1 p123007 (by decide))
      (single 1 p123482560884923 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.2

theorem row2 : sd (X + 2) = 270 :=
  (joinRec (single 3 p13 (by decide))
      (joinRec (single 1 p2 (by decide))
      (joinRec (single 1 p5 (by decide))
      (single 1 p711411321274834021 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.2

theorem row3 : sd (X + 3) = 270 :=
  (joinRec (single 3 p31 (by decide))
      (joinRec (single 1 p153059 (by decide))
      (joinRec (single 1 p1216087 (by decide))
      (single 1 p2818657 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.2

theorem row4 : sd (X + 4) = 270 :=
  (joinRec (single 4 p3 (by decide))
      (joinRec (single 2 p2 (by decide))
      (single 1 p48239835581506492103 (by decide)) (by decide +kernel)) (by decide +kernel)).2.2

theorem row5 : sd (X + 5) = 270 :=
  (joinRec (single 3 p17 (by decide))
      (joinRec (single 1 p61 (by decide))
      (joinRec (single 1 p64567 (by decide))
      (single 1 p807725180183 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.2

theorem row6 : sd (X + 6) = 270 :=
  (joinRec (single 3 p11 (by decide))
      (joinRec (single 1 p2 (by decide))
      (joinRec (single 1 p37 (by decide))
      (single 1 p158686891875729521 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.2

theorem row7 : sd (X + 7) = 270 :=
  (joinRec (single 3 p5 (by decide))
      (joinRec (single 1 p3 (by decide))
      (joinRec (single 1 p153581513 (by decide))
      (single 1 p271381738129 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.2

theorem row8 : sig (Y + 0) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ) :=
  (joinRec (single 3 p11 (by decide))
      (joinRec (single 2 p23 (by decide))
      (joinRec (single 1 p2 (by decide))
      (joinRec (single 1 p461595969636829 (by decide))
      (single 1 p166320019116203191 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.1

theorem row9 : sig (Y + 1) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ) :=
  (joinRec (single 3 p7 (by decide))
      (joinRec (single 2 p41 (by decide))
      (joinRec (single 1 p101 (by decide))
      (joinRec (single 1 p1301728096405141 (by decide))
      (single 1 p1426155140304541 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.1

theorem row10 : sig (Y + 2) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ) :=
  (joinRec (single 3 p3 (by decide))
      (joinRec (single 2 p2 (by decide))
      (joinRec (single 1 p163 (by decide))
      (joinRec (single 1 p24295542994859 (by decide))
      (single 1 p252773934201960286859 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.1

theorem row11 : sig (Y + 3) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ) :=
  (joinRec (single 3 p5 (by decide))
      (joinRec (single 2 p43 (by decide))
      (joinRec (single 1 p67 (by decide))
      (joinRec (single 1 p80599 (by decide))
      (single 1 p86620139182098209087022941 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.1

theorem row12 : sig (Y + 4) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ) :=
  (joinRec (single 3 p19 (by decide))
      (joinRec (single 2 p31 (by decide))
      (joinRec (single 1 p2 (by decide))
      (joinRec (single 1 p3797 (by decide))
      (single 1 p2159809635079173793353197621 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.1

theorem row13 : sig (Y + 5) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ) :=
  (joinRec (single 3 p13 (by decide))
      (joinRec (single 2 p97 (by decide))
      (joinRec (single 1 p3 (by decide))
      (joinRec (single 1 p403208904632207 (by decide))
      (single 1 p4323598552164119 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.1

theorem row14 : sig (Y + 6) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ) :=
  (joinRec (single 3 p2 (by decide))
      (joinRec (single 2 p37 (by decide))
      (joinRec (single 1 p109756583 (by decide))
      (joinRec (single 1 p203945453 (by decide))
      (single 1 p440993529687744311 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.1

theorem row15 : sig (Y + 7) = ({3} + ({2} + ({1} + ({1} + {1}))) : Multiset ℕ) :=
  (joinRec (single 3 p17 (by decide))
      (joinRec (single 2 p29 (by decide))
      (joinRec (single 1 p6047 (by decide))
      (joinRec (single 1 p155891 (by decide))
      (single 1 p27756614014258541750869 (by decide)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).2.1


theorem runs : H1 := by
  constructor
  · intro i hi
    interval_cases i
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
  · intro i hi
    interval_cases i
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15

theorem witnessedBounds :
    (1 ≤ leastRunSd 8 ∧ leastRunSd 8 ≤ X) ∧
    (1 ≤ A034173 8 ∧ A034173 8 ≤ Y ∧ ∀ i : ℕ, i < 8 → sig (A034173 8+i) = sig (A034173 8)) :=
  bounds runs

end RunCertificates

theorem OMA.solution : OMA.R_oeis_a280074_R3.H1 := RunCertificates.runs
