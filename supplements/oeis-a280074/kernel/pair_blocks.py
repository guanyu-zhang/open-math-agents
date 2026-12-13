"""Generate finite Lean proofs for the residual fourth-power rectangles."""
from math import isqrt
from pathlib import Path
from sys import argv

P = [v for v in range(23, 40001) if all(v % d for d in range(2, isqrt(v) + 1))]
CAP = 15629706728408103441375
LEAF = 48500


def weight(p, q):
    if p == q:
        return 0
    if p*q > 100000:
        return (12*CAP // (p*q)**4) + 4
    ans = 10
    for r in (13, 17, 19, *P[:80]):
        if r >= min(p, q):
            break
        ans += 54
        if p*q*r > 100000:
            ans += 170*CAP // (p*q*r)**4
        else:
            for b in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
                if b >= r:
                    break
                ans += 640 + 2550*CAP // (p*q*r*b)**4
    return ans


def sparse(p):
    vals = [0]
    for q in P:
        if p*q > 380000:
            break
        vals.append(vals[-1]+weight(p,q))
    return vals


EXTRA = [sparse(p) for p in P]


def cost(a, b, c, d):
    s = (b-a)*(d-c)
    for v in EXTRA[a:b]:
        s += v[min(d, len(v)-1)] - v[min(c, len(v)-1)]
    return s


def code(nums):
    return '[' + ','.join(str(n) for n in nums) + ']'


def bn(a,b):
    return f'b{a}_{b}'


def leaf_name(i):
    return f'Piece{i:05d}'


def unit(name, body, imports='import PairBasis\n'):
    return imports + '\nnamespace PowerFour.Blocks\n\n' + body + '\nend PowerFour.Blocks\n'


def test(thm, prop):
    return ('set_option maxRecDepth 60000 in\nset_option maxHeartbeats 1000000000 in\n'
            f'theorem {thm} : {prop} = true := by decide +kernel\n')


class Generator:
    def __init__(self, root):
        self.root = root
        self.splits = set()
        self.parts = []
        self.join = {}
        self.leaves = {}
        self.ordinal = 0
        self.files = []

    def write(self, name, data):
        (self.root / (name+'.lean')).write_text(data)
        self.files.append(name)

    def piece(self, amount, prop):
        i = len(self.parts)
        name = leaf_name(i)
        thm = f'p{i}'
        self.write(name, unit(name, test(thm,prop)))
        self.parts.append((amount,name))
        return (thm, [name])

    def block(self, a,b,c,d):
        cost_here = cost(a,b,c,d)
        label = 'node' + str(self.ordinal)
        self.ordinal += 1
        prop = f'slab {bn(a,b)} {bn(c,d)}'
        if cost_here <= LEAF:
            return self.piece(cost_here, prop)
        if b-a == 1 and d-c == 1:
            # Split the seven residues into consecutive nonempty parts.
            step = max(1, LEAF*7//cost_here)
            proofs, imports = [], []
            for i in range(1,8,step):
                seq = list(range(i,min(i+step,8)))
                t, files = self.piece(cost_here*len(seq)//7,
                    f'{code(seq)}.all (offset {P[a]} {P[c]})')
                proofs.append(t)
                imports.extend(files)
            e = proofs[-1]
            for key in reversed(proofs[:-1]):
                e = f'(joinOffsets {key} {e})'
            term = f'@atOffsets {bn(a,b)} {bn(c,d)} {P[a]} {P[c]} _ rfl rfl (by rfl) (by decide +kernel) {e}'
            size = 1
        else:
            if b-a >= d-c:
                mid = (a+b)//2
                self.splits.add((a,b))
                left = self.block(a,mid,c,d)
                right = self.block(mid,b,c,d)
                term = f'@composeX {bn(a,b)} {bn(a,mid)} {bn(mid,b)} {bn(c,d)} rfl {left[0]} {right[0]}'
            else:
                mid = (c+d)//2
                self.splits.add((c,d))
                left = self.block(a,b,c,mid)
                right = self.block(a,b,mid,d)
                term = f'@composeY {bn(c,d)} {bn(a,b)} {bn(c,mid)} {bn(mid,d)} rfl {left[0]} {right[0]}'
            imports = left[1] + right[1]
            size = 1 + self.join.get(left[0],('',0))[1] + self.join.get(right[0],('',0))[1]
        item = f'theorem {label} : {prop} = true :=\n  {term}\n'
        self.join[label] = (item,size)
        self.leaves[label] = (imports,term)
        return (label,imports)

    def definitions(self,a,b):
        if (a,b) not in self.splits:
            return f'def {bn(a,b)} : List Nat := {code(P[a:b])}\n'
        mid = (a+b)//2
        return (self.definitions(a,mid)+self.definitions(mid,b)
            +f'def {bn(a,b)} : List Nat := {bn(a,mid)} ++ {bn(mid,b)}\n')

    def generate(self):
        n = len(P)
        root, ids = self.block(0,n,0,n)
        decls = self.definitions(0,n)
        decls += """
theorem joinOffsets {p q : Nat} {l r : List Nat}
    (a : l.all (offset p q) = true) (b : r.all (offset p q) = true) :
    (l ++ r).all (offset p q) = true := by
  rw [List.all_append, a, b]
  rfl
"""
        self.write('PairBasis',unit('PairBasis',decls,'import RectFour\n'))
        # Single pass of smaller assembly modules. Dependencies in the tree
        # always precede their parents.
        batches=[]
        import re
        deps = {}
        entries = list(self.join.items())
        for i in range(0,len(entries),70):
            tag = f'Join{i//70:03d}'
            batch = entries[i:i+70]
            pieces, groups = set(),set()
            for k,(body,_) in batch:
                for j in re.findall(r'\bp([0-9]+)\b',body):
                    pieces.add(leaf_name(int(j)))
                for key in re.findall(r'\bnode[0-9]+\b',body):
                    if key in deps and deps[key]!=tag:
                        groups.add(deps[key])
                deps[k]=tag
            sources=sorted(pieces)+sorted(groups)
            self.write(tag, unit(tag, '\n'.join(v[0] for _,v in batch),
                'import PairGlue\n'+''.join('import '+k+'\n' for k in sources)))
            batches.append(tag)
        tail=f'''
set_option maxRecDepth 150000 in
set_option maxHeartbeats 200000000 in
theorem baseTable : low = [17,19] ++ {bn(0,n)} := by decide +kernel

theorem allPairs : slab {bn(0,n)} {bn(0,n)} = true := {root}
'''
        self.write('CombinedPairs',unit('CombinedPairs',tail,'import '+batches[-1]+'\n'))
        plan = sorted(self.parts, reverse=True)
        (self.root/'order-pairs').write_text(''.join(f'{v} {k}\n' for v,k in plan))
        (self.root/'order-join').write_text(''.join(k+'\n' for k in batches+['CombinedPairs']))
        print(len(self.parts),len(entries),len(batches),len(self.splits),sum(v for v,_ in plan))


if __name__=='__main__':
    Generator(Path(argv[1])).generate()
