#!/usr/bin/env python3
"""The base of the monotone engine (t0_mono_base): how often is r, a counted child of g in M,
not counted in T = M.take x?  And o_T(g) <= o_N(g) in both cases.

usage: nice -n 15 python3 base_case.py CAP LOG        (the sets below 100 MB, a sample of at most CAP matrices each)
       nice -n 15 python3 base_case.py ex             (one example)
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../t0-seeds'))
from common import *
from pv2 import load

def step_t0(M):
    """(r, g) if M's last column has type t = 0 with a parent r that has a parent g, else None."""
    x = len(M) - 1
    if x < 2 or M[x][1] != 0 or M[x][0] == 0: return None
    C = Ctx(M)
    r = None
    for j in range(x - 1, -1, -1):
        if M[j][0] < M[x][0]: r = j; break
    if r is None: return None
    g = None
    for j in range(r - 1, -1, -1):
        if M[j][0] < M[r][0]: g = j; break
    if g is None: return None
    return C, r, g

def measure(M, stat, ex):
    s = step_t0(M)
    if s is None: return
    C, r, g = s
    if not C.counted(g, r): return
    x = len(M) - 1
    T = Ctx(M[:x])
    cT = T.counted(g, r)
    key = 'counted in T' if cT else 'not counted in T'
    stat[key] += 1
    for n in (2, 3):
        N = Ctx(expand(M, n))
        ok = le(T.o(g), N.o(g))
        stat[key + (' : o_T(g) <= o_N(g)' if ok else ' : FAIL')] += 1
        if not ok and len(ex) < 5: ex.append(mstr(M))
    if not cT and len(ex) < 3 and 'first' not in stat:
        stat['first'] = 1
        ex.append('example (not counted in T): ' + mstr(M))

if __name__ == '__main__':
    stat = collections.Counter(); ex = []
    if sys.argv[1] == 'ex':
        M = [(0,0,0),(1,1,1),(2,1,0),(1,1,1),(2,0,0)]
        print(mstr(M), 'standard:', std(M))
        measure(M, stat, ex)
        C, r, g = step_t0(M); T = Ctx(M[:-1])
        print('r =', r, 'g =', g, 'counted in M:', C.counted(g, r), 'counted in T:', T.counted(g, r))
        for n in (2, 3):
            N = Ctx(expand(M, n))
            print('n =', n, 'o_T(g) =', tstr(T.o(g)), ' o_N(g) =', tstr(N.o(g)), ' o_M(g) =', tstr(C.o(g)))
        print(dict(stat))
        sys.exit(0)
    cap = int(sys.argv[1])
    outf = sys.argv[2]
    names = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../t0-seeds/nonbig.txt')).read().split()
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = 0
    with open(outf, 'w') as out:
        for f in sets:
            nm = f.split('/')[-1]
            if os.path.getsize(f) == 0: continue
            data = load(f)
            if cap and len(data) > cap:
                random.seed(11); data = random.sample(list(data), cap)
            for M in data:
                tot += 1
                try:
                    measure([tuple(c) for c in M], stat, ex)
                except Exception as e:
                    stat['error'] += 1
                    if stat['error'] <= 3: print('error', nm, repr(e), file=out)
            print(nm, len(data), file=out, flush=True)
        print('TOTAL matrices', tot, file=out)
        for k_, v_ in sorted(stat.items()): print(' ', k_, v_, file=out)
        for e in ex: print(e, file=out)
