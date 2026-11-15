"""Graft test of the component forms (2026-11-16, agent T0): the component forms T0S2CompW, T0S3CompW on S2 / S3 configurations built
from the bases where HUAC-type statements fail: the 28-column Bad2 matrix of WfB2SFalse.lean (B2Step false), the
32-column counterexample to HUAC, the 39-column matrix where AbsWN fails.
For every prefix K (length >= 3) of a base and every a from 1 to (last row-0 entry + 1): the matrix K ++ [(a,0,0)].
Also K ++ [c, (a,0,0)] for one extra column c = (e0+1, b, d), b in 0..(e1+1), d in 0..1.
Only standard matrices below SRO.  x = last column, r = P_0(x), g = P_0(r), p = P_0(g), T = M.take x.
  S2 configuration (r the bump child of g, rows 1, 2 of g nonzero) with a weakly changed child k of r:
      CF2: every component of v_T(k) at a level u <= v_T(k) is 0 or <= a component of v_M(k)     (T0S2CompW)
      SUM2: omega^G0 + omega^G0' <| omega^(G0+1);  S2: v_N(g) <| v_M(g) for n = 2, 3
  S3 configuration (g the bump child of p, rows 1, 2 of p nonzero) with a weak drop at r:
      CF3: every component of v_T(r) at a level u <= v_T(r) is 0 or <= a component of v_M(r)     (T0S3CompW)
      SUM3: omid + o_T(r) <| o_M(r);  S3: v_N(p) <| v_M(p) for n = 2, 3
usage: nice -n 15 python3 graft_comp.py > graft_comp.log"""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds')
from common import *
from resid import comp_form, init
BASES = {
 'B2S28': [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 0), (3, 2, 1), (4, 2, 1), (5, 2, 0), (3, 2, 1), (4, 2, 1), (5, 2, 0), (3, 2, 0), (4, 3, 1), (5, 3, 1), (6, 3, 0), (4, 3, 1), (5, 3, 1), (6, 2, 0), (5, 3, 1), (5, 3, 0), (6, 4, 1), (7, 4, 1), (8, 3, 0), (8, 2, 0)],
 'HUAC32': [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 0), (3, 2, 1), (4, 2, 1), (5, 2, 0), (3, 2, 1), (4, 2, 0), (5, 3, 1), (6, 3, 1), (7, 2, 0), (6, 3, 0), (7, 4, 1), (8, 4, 1), (9, 2, 0), (8, 4, 0), (9, 5, 1), (10, 5, 1), (7, 4, 1), (8, 4, 1), (8, 4, 0), (9, 5, 1), (10, 5, 1), (11, 2, 0), (10, 5, 0), (11, 6, 1)],
 'Abs39': [(0,0,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,0),(3,2,1),(4,2,1),(5,2,0),(3,2,1),(4,2,1),(5,1,0),(6,2,1),(7,2,1),(8,2,0),(6,2,1),(7,2,1),(8,1,0),(9,2,1),(10,2,1),(11,2,0),(9,2,1),(10,2,1),(11,1,0),(12,1,0),(12,1,0),(12,0,0),(13,1,1),(14,1,1),(14,1,1),(10,2,0),(11,3,1),(12,3,1),(13,1,0),(14,1,0),(15,0,0)],
}
cnt = collections.Counter(); seen = set()
def test(M, tag):
    M = [tuple(c) for c in M]
    key = tuple(M)
    if key in seen: return
    seen.add(key)
    x = len(M) - 1
    if not (M < SRO) or not std(M): cnt['not standard'] += 1; return
    C = Ctx(M)
    if not C.ok: return
    cnt['standard'] += 1
    r = C.e.par(0, x)
    if r is None: return
    g = C.e.par(0, r)
    if g is None: return
    p = C.e.par(0, g)
    T = Ctx(M[:x])
    if not T.ok: return
    isS2 = M[r] == C.e.bump(g) and C.e12(g)
    isS3 = p is not None and C.e12(p) and M[g] == C.e.bump(p)
    if isS2:
        cnt['S2 configurations'] += 1
        wk = [k for k in C.ch(r) if k < x and T.o(k) != C.o(k) and not lhdE(T.v(k), C.v(k))]
        if wk:
            G0 = sumN([C.o(c) for c in C.ch(r) if c < x]); G0p = sumN([T.o(c) for c in T.ch(r)])
            sm = lhd(app(omega(G0), omega(G0p)), omega(app(G0, ONE)))
            cf = all(comp_form(T.v(k), C.v(k)) for k in wk)
            res = []
            for n in (2, 3):
                CN = Ctx(expand(M, n)); res.append(lhd(CN.v(g), C.v(g)) if CN.ok else None)
            cnt['S2 weak child: CF2 %s, SUM2 %s, S2 %s' % (cf, sm, res)] += 1
            print('%s S2 weak len %d k=%s CF2=%s SUM2=%s S2=%s  %s' % (tag, len(M), wk, cf, sm, res, mstr(M) if not cf else mstr(M[-5:])))
    if isS3:
        cnt['S3 configurations'] += 1
        if not lhd(T.o(r), C.o(r)):
            o = C.o(r); omid = (o[0], init(o[1]), Z); ot = T.o(r)
            sm = lhd(app(omid, ot), o)
            leaf = ot[1] == Z and ot[2] == Z
            cf = comp_form(T.v(r), C.v(r))
            res = []
            for n in (2, 3):
                CN = Ctx(expand(M, n)); res.append(lhd(CN.v(p), C.v(p)) if CN.ok else None)
            cnt['S3 weak drop: leaf %s, CF3 %s, SUM3 %s, S3 %s' % (leaf, cf, sm, res)] += 1
            print('%s S3 weak len %d r=%d CF3=%s SUM3=%s S3=%s  %s' % (tag, len(M), r, cf, sm, res, mstr(M) if not cf else mstr(M[-5:])))
for name, M0 in BASES.items():
    for k in range(3, len(M0) + 1):
        K = M0[:k]; e0, e1, e2 = K[-1]
        for a in range(1, e0 + 2):
            test(K + [(a, 0, 0)], name)
        for b in range(0, e1 + 2):
            for d in (0, 1):
                c = (e0 + 1, b, d)
                for a in range(1, e0 + 3):
                    test(K + [c, (a, 0, 0)], name)
for k_, v in sorted(cnt.items()): print(v, k_)
