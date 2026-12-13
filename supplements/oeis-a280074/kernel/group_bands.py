"""Generate interval joins. The Lean proof checks every common endpoint."""
from pathlib import Path
import sys
from high_blocks import strips, tree
from near_blocks import plan, RANGES


def panel_proofs(dest):
    cells = plan()
    n = len(cells)
    assert n == 146
    s = 'import NearGlue\n' + ''.join(f'import Patch{i}\n' for i in range(n))
    s += '\nnamespace Near\nset_option maxHeartbeats 40000000\n\n'
    for r, (a,b,d,_) in enumerate(RANGES):
        lines = {}
        for i,(t,j,k,*_) in enumerate(cells):
            if t==r:
                items=lines.setdefault(j,[])
                assert k==len(items)
                items.append(f'Patch{i}.checked')
        vertical = [tree(lambda x,y:f'(horizontal {x} {y})',row) for row in lines.values()]
        expr=tree(lambda x,y:f'(vertical {x} {y})',vertical)
        s+=f'theorem panel{r} : Area {a} {b} 3001 {d} :=\n  {expr}\n\n'
    s+='end Near\n'
    (dest/'SmallPanels.lean').write_text(s)
    s='import SmallPanels\n'+''.join(f'import Band{i}\n' for i,*_ in strips())
    parts = [f'(near panel{i})' for i in range(6)]
    for i,h,e,rs in strips():
        if rs[0][1]>3001:
            assert RANGES[i+6][:3]==(h,e,rs[0][1])
            parts.append(f'(mixed panel{i+6} BigPair.Line{i}.band)')
        else:
            parts.append(f'(far BigPair.Line{i}.band)')
    body=tree(lambda x,y:f'(combine {x}\n    {y})',parts)
    s+=f'''
namespace Near
open Cubic
theorem allStrips : Strip 3001 1200001 :=
  {body}

theorem allPairs : ∀ p ∈ medium, ∀ q ∈ medium, q < p → Good p q := fromStrip allStrips
end Near

#print axioms Near.allPairs
'''
    (dest/'AllBands.lean').write_text(s)


if __name__=='__main__':
    panel_proofs(Path(sys.argv[1]))
