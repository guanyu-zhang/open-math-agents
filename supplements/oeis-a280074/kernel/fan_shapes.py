"""Generate the five position tables with independent kernel checks."""
from itertools import permutations
from pathlib import Path
import sys


def emit(d):
    k = 0 if d <= 4 else 1 if d == 5 else 2
    src = """import FanLiteral
set_option maxRecDepth 120000
set_option maxHeartbeats 600000000
set_option Elab.async false
namespace Fan
"""
    names = []
    for i, pref in enumerate(permutations(range(8), k)):
        name = f'plate{d}_{i}'
        src += f'def {name} : Plate := plateValue {d} {k} {i}\n'
        src += f'theorem {name}_eq : {name} = make {d} ((extend {d-k} {list(pref)}).filter (fun js => js.contains 0)) := by decide +kernel\n'
        names.append(name)
    eq = 'rfl'
    for name in reversed(names):
        eq = f'attach {name}_eq (\n    {eq})'
    src += f"""def list{d} : List Plate := [{','.join(names)}]
theorem cover{d} : covered list{d} {d} := by
  apply layout_ok (k:={k}) (by decide)
  · exact {eq}
  · decide +kernel
#print axioms cover{d}
end Fan
"""
    return src


if __name__ == '__main__':
    for d in range(3, 8):
        (Path(sys.argv[1])/f"FanTable{d}.lean").write_text(emit(d))
