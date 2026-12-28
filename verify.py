"""Reproduce the two theorems with Python 3.9+ and a C++17 compiler.

Run python3 -I -B verify.py for the full check. The --main-only option omits
the exact-support appendix and requires no example file. Progress goes to
stderr and deterministic results go to stdout. No output file is read.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations as choose, permutations, product
from math import factorial
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def run(*cmd, data=b''):
    p = subprocess.run(cmd, input=data, capture_output=True)
    if p.returncode:
        raise RuntimeError((cmd[0], p.returncode, p.stdout[-500:], p.stderr[-500:]))
    return p.stdout, p.stderr


def compile_test(folder, name):
    exe = str(Path(folder) / name)
    run(os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
        str(ROOT / (name + '.cpp')), '-o', exe)
    return exe


def statistics(raw):
    fields = raw.decode('ascii').split()
    assert fields and len(fields) % 2 == 0
    assert len(set(fields[::2])) * 2 == len(fields)
    print(raw.decode('ascii').strip(), file=sys.stderr, flush=True)
    return {k: int(v) for k, v in zip(fields[::2], fields[1::2])}


def generate():
    data, log = run(sys.executable, '-I', '-B', '-S', str(ROOT / 'kernels.py'))
    layers = [list(map(int, row.split())) for row in log.splitlines()]
    assert [k for k, _, _ in layers] == list(range(1, len(layers) + 1))
    count = len(data.splitlines())
    assert count == sum(last for _, _, last in layers) > 0
    # Recheck every terminal family from its printed rows.
    for row in data.splitlines():
        size, width, *edges = map(int, row.split())
        assert 1 <= size <= 15 and len(set(edges)) == len(edges) == size
        family = decode(width, edges)
        assert all(a & b for a, b in choose(family, 2))
        missed = {tuple(i for i, e in enumerate(family) if e.isdisjoint(pair))
                  for pair in choose(range(width), 2)}
        assert () not in missed and all((i,) in missed for i in range(size))
    return data, dict(count=count, layers=layers, sha256=sha256(data).hexdigest())


def decode(n, masks):
    assert all(0 < v < 1 << n for v in masks)
    rows = [frozenset(i for i in range(n) if v & (1 << i)) for v in masks]
    assert all(len(e) == 4 for e in rows) and len(set(rows)) == len(rows)
    assert set().union(*rows) == set(range(n))
    return rows


def escape(F, V, k):
    return all(any(e.isdisjoint(p) for e in F) for p in choose(V, k))


def check_family(F, n, size):
    assert len(F) == len(set(F)) == size
    assert all(len(e) == 4 for e in F) and set().union(*F) == set(range(n))
    assert all(a & b for a, b in choose(F, 2))
    assert escape(F, range(n), 3)


def models():
    # The cyclic construction and the second construction in the references.
    blocks = [set(range(i, i + 3)) for i in [0, 3, 6]]
    rows = {frozenset(blocks[i] | {p}) for i in range(3)
            for p in sorted(blocks[(i + 1) % 3])[:2]}
    first = rows | {frozenset(t + (9,)) for t in choose(range(9), 3)
                    if all(e.intersection(t) for e in rows)}
    B, D = {2, 3}, {7, 8, 9}
    second = {frozenset(range(4))} | {frozenset(D | {b}) for b in B}
    for t in choose(range(4, 7), 2):
        second.add(frozenset(B.union(t)))
        second.update(frozenset(t + (i, j)) for i in range(4) for j in D)
    return {'cyclic': first, 'second': second}


def classes(F):
    groups = {}
    for i in range(10):
        groups.setdefault(sum(i in e for e in F), []).append(i)
    return groups


def maps(F, G):
    # All bijections preserving degrees, followed by an exact edge test.
    a, b = classes(F), classes(G)
    if {d: len(v) for d, v in a.items()} != {d: len(v) for d, v in b.items()}:
        return
    keys = sorted(a)
    for targets in product(*(permutations(b[d]) for d in keys)):
        p = [None] * 10
        for d, target in zip(keys, targets):
            for i, j in zip(a[d], target):
                p[i] = j
        if {frozenset(p[i] for i in e) for e in F} == G:
            yield p


def classify(line, refs):
    w, *masks = map(int, line.split())
    assert w == 9 and len(masks) == 42
    F = set(decode(w + 1, masks))
    check_family(F, 10, 42)
    # A disjoint pair must use the same outside point. Confirm that the
    # disjointness graph is connected before using the provisional label w.
    T = {e - {w} for e in F if w in e}
    assert T
    reached = {min(T, key=sorted)}
    while reached != T:
        extra = {t for t in T - reached if any(not t & u for u in reached)}
        assert extra
        reached.update(extra)
    matches = {key: list(maps(F, G)) for key, G in refs.items()}
    key, = [name for name, pairs in matches.items() if pairs]
    return dict(model=key, rows=sorted(masks), outside=w, connected=len(T),
                bijections=len(matches[key]), one_map=matches[key][0])


def main_result(exe, data, count):
    refs = models()
    orders = {}
    for key, F in refs.items():
        check_family(F, 10, 42)
        orders[key] = sum(1 for _ in maps(F, F))
        assert orders[key] > 0 and factorial(10) % orders[key] == 0
    assert not list(maps(*refs.values()))
    report = dict(automorphisms=orders,
                  labelled=sum(factorial(10) // a for a in orders.values()))
    for g in (43, 42):
        args = [] if g == 43 else ['42']
        raw, leaves = run(exe, *args, data=data)
        info = statistics(raw)
        assert info['target'] == g and info['kernels'] == count
        assert info['visits'] >= count
        report[str(g)] = info
        if g == 43:
            assert not leaves and info['survivors'] == 0
        else:
            assert info['survivors'] == len(leaves.splitlines()) > 0
            examples = [classify(row, refs) for row in leaves.splitlines()]
            assert all(e['bijections'] == orders[e['model']] for e in examples)
            report['examples'] = examples
            report['observed'] = Counter(e['model'] for e in examples)
            assert set(report['observed']) == set(refs)
    return report


def positive_kernel(n, F):
    # Give the search a critical subfamily from an actual example.
    V = set(range(n))
    x = max(sorted(V), key=lambda p: sum(p in e for e in F))
    K = [e for e in F if x not in e]
    assert escape(K, V, 2)
    for e in list(K):
        smaller = [f for f in K if f != e]
        if escape(smaller, V, 2):
            K = smaller
    W = sorted(set().union(*K))
    assert x not in W and escape(K, W, 2)
    assert all(not escape([f for f in K if f != e], W, 2) for e in K)
    row = [len(K), len(W)] + [sum(1 << W.index(i) for i in e) for e in K]
    return (' '.join(map(str, row)) + '\n').encode()


def support_test(exe, data, lo, hi, g, count, positive):
    raw, err = run(exe, str(lo), str(hi), str(g), data=data)
    assert not err
    z = statistics(raw)
    assert (z['lo'], z['hi'], z['target'], z['kernels']) == (lo, hi, g, count)
    assert z['considered'] > 0 and z['visits'] > 0
    assert (z['survivors'] > 0) == positive
    return z


def exact_support(exe, data, count):
    # hi == 0 denotes no upper limit on the support.
    tests = [(9, 9, 42), (10, 0, 43), (11, 0, 42), (12, 0, 40),
             (13, 0, 38), (14, 0, 36), (17, 0, 1)]
    excluded = [support_test(exe, data, lo, hi, g, count, False)
                for lo, hi, g in tests]
    witnesses = json.loads((ROOT / 'witnesses.json').read_text())
    positive, maxima = [], {}
    assert set(witnesses) == {str(n) for n in range(7, 17)}
    for n in range(7, 17):
        bounds = [g - 1 for lo, hi, g in tests if lo <= n and (not hi or n <= hi)]
        if n <= 8:
            bounds.append(35)  # Elementary cases in the appendix.
        m = min(bounds)
        F = decode(n, witnesses[str(n)])
        check_family(F, n, m)
        positive.append(support_test(exe, positive_kernel(n, F), n, n, m, 1, True))
        maxima[str(n)] = m
    assert (17, 0, 1) in tests
    return dict(maxima=maxima, exclusions=excluded, controls=positive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--main-only', action='store_true', help='omit the support appendix')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        data, catalogue = generate()
        count = catalogue['count']
        report = dict(catalogue=catalogue, main=main_result(compile_test(work, 'upper'), data, count))
        if not args.main_only:
            report['support'] = exact_support(compile_test(work, 'support'), data, count)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
