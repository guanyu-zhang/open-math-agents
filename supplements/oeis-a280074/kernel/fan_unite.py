"""Assemble sectors. The equality with the upstream spectrum is checked in Lean."""
from pathlib import Path
from fan_blocks import primes,tree
import sys


def finish(dest):
    qs=primes()[1][5:]
    assert len(qs)==424 and qs[0]==17
    e=tree(lambda x,y:f'({x} ++ {y})',[f'[{q}]' for q in qs])
    t=tree(lambda x,y:f'(add {x}\n    {y})',[f'(one Sector{q}.verified)' for q in qs])
    s=''.join(f'import Sector{q}\n' for q in qs)
    s+=f"""
namespace Fan.Union
open Cubic BatchCube
set_option maxRecDepth 80000
set_option maxHeartbeats 300000000
set_option Elab.async false

def covers (xs : List ℕ) := ∀ p ∈ xs, fixed p

theorem one {{p : ℕ}} (h : fixed p) : covers [p] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rwa [hq]

theorem add {{xs ys : List ℕ}} (a : covers xs) (b : covers ys) : covers (xs ++ ys) :=
  fun p m => (List.mem_append.mp m).elim (a p) (b p)

def indices : List ℕ := {e}

theorem full : odds.filter (Nat.ble 17) = indices := by decide +kernel

theorem sectors : covers indices :=
  {t}

theorem done : Fan.all := by
  intro q m l
  apply sectors
  rw [← full,odds_eq,List.mem_filter,Nat.ble_eq]
  exact ⟨m,l⟩

end Fan.Union
#print axioms Fan.Union.done
"""
    (dest/'FanUnion.lean').write_text(s)


if __name__=='__main__':
    finish(Path(sys.argv[1]))
