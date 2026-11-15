"""The shortest standard matrices found that violate the fields VSmallRAll / FrameClosed of Inv3V3 (2026-11-15, agent QN).
Candidates as in graft3.py (M = N[:k] ++ [bump(q)]); for each M in the configuration qn where a target fails,
the expansions M[2] are scanned for the shortest prefix that violates VSmallRAll or FrameClosed (cex_inv.check).
usage: CAP=200 TOP=150 python3 graft_min.py SETNAME..."""
import sys, os, json, collections, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import graft3 as G3
from graft3 import *
import cex_inv as CI
if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '200')); TOP = int(os.environ.get('TOP', '150'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1][:-4] in names]
    seen = set(); seenb = set(); fails = []
    for f in sets:
        bases = []
        for m_ in load(f):
            M = [tuple(c) for c in m_]; key = mstr(M)
            if key in seenb: continue
            b = bases_of(M)
            if not b: continue
            seenb.add(key); bases.append((M, b))
        bases.sort(key=lambda t: len(t[0]))
        for A, trip in bases[:CAP]:
            for n in (2, 3):
                N = [tuple(c) for c in trio.expand([list(c) for c in A], n)]
                for (r, q, j) in trip:
                    x = (A[q][0] + 1, A[q][1], 1)
                    for k in range(len(A) - 1, len(N) + 1):
                        M1 = N[:k] + [x]; key = mstr(M1)
                        if key in seen: continue
                        seen.add(key)
                        if not M1 < SRO or len(M1) > 34: continue
                        if not std(M1): continue
                        c, e_ = measure(M1)
                        if c.get('T2VRAQNDom.Lc.FAIL') or c.get('T2SeedQNDomF.FAIL'):
                            fails.append((len(M1), M1, bool(c.get('T2VRAQNDom.Lc.FAIL')), bool(c.get('T2SeedQNDomF.FAIL'))))
    fails.sort(key=lambda t: t[0])
    print('matrices (at most 34 columns) where a target fails:', len(fails))
    print('shortest where T2VRAQNDom fails:', min([t[0] for t in fails if t[2]] or [None]),
          ' shortest where T2SeedQNDomF fails:', min([t[0] for t in fails if t[3]] or [None]))
    best = {}
    for ln, M1, fv, ff in fails[:TOP]:
        N2 = [tuple(c) for c in trio.expand([list(c) for c in M1], 2)]
        for jx in range(len(M1), len(N2) + 1):
            rr = CI.check(N2[:jx])
            if rr and (rr[0] or rr[1]):
                for name, lst in (('VSmallRAll', rr[0]), ('FrameClosed', rr[1])):
                    if lst and (name not in best or jx < best[name][0]): best[name] = (jx, mstr(N2[:jx]), lst[:2], mstr(M1))
                if rr[0] and rr[1]: break
    for k, v in best.items(): print('shortest prefix violating', k, ':', v)
