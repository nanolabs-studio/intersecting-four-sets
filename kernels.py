"""Generate all critical intersecting families of fours with cover number 3.
Only Python's standard library is needed. A point is labelled 0,1,...,n-1.
Rows are tuples of four points. No catalogue or target count is read.
"""
from collections import defaultdict
from itertools import combinations
import sys

def relabel(F):
    # Every return value encodes the whole family after a permutation.
    # A missed identification could only slow the search down.
    V = sorted(set().union(*F))
    incident = {x: [i for i, e in enumerate(F) if x in e] for x in V}
    def label(parts):
        color = {x: i for i, cell in enumerate(parts) for x in cell}
        row = [tuple(sorted(color[x] for x in e)) for e in F]
        groups = defaultdict(list)
        for x in V:
            groups[color[x], tuple(sorted(row[i] for i in incident[x]))].append(x)
        cells = [groups[k] for k in sorted(groups)]
        for i, cell in enumerate(cells):
            if any(incident[x] != incident[cell[0]] for x in cell):
                return min(label(cells[:i] + [[x], [y for y in cell if y != x]]
                                 + cells[i+1:]) for x in cell)
        perm = {x: i for i, x in enumerate(y for c in cells for y in c)}
        return tuple(sorted(tuple(sorted(perm[x] for x in e)) for e in F))
    return label([[x for x in V if len(incident[x]) == d]
                  for d in sorted({len(incident[x]) for x in V})])

def missed(F):
    # A bit for each row. Repeating a point also tests one-point covers.
    n = 1 + max(map(max, F))
    absent = [(1 << len(F)) - 1] * n
    for i, e in enumerate(F):
        for x in e:
            absent[x] -= 1 << i
    return {absent[x] & absent[y]: (x,y) for x in range(n) for y in range(x+1)}

def kernels():
    layer = {((0,1,2,3),)}
    while layer:
        following = set()
        terminal = 0
        for F in sorted(layer):
            gap = missed(F)
            if 0 not in gap:
                terminal += 1
                yield F
                continue
            n = 1 + max(map(max, F))
            available = sorted(set(range(n)) - set(gap[0]))
            for k in range(1,5):
                for P in combinations(available,k):
                    if any(set(P).isdisjoint(e) for e in F):
                        continue
                    G = F + (P + tuple(range(n,n+4-k)),)
                    witness = missed(G)
                    if all((1 << i) in witness for i in range(len(G))):
                        following.add(relabel(G))
        print(len(F), len(layer), terminal, file=sys.stderr, flush=True)
        layer = following

if __name__ == '__main__':
    for F in kernels():
        print(len(F), 1 + max(map(max,F)), *(sum(1 << x for x in e) for e in F))
