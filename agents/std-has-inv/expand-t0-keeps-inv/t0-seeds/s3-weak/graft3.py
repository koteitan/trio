"""Graft test 3 (2026-11-15, agent T0): S3 configurations with a weak drop at r = x - 1, built from the 32-column
counterexample to HUAC (V3HUACFalse.lean) and from the matrices where the drop-side absorption fails.
For every prefix K of the base matrix whose last column p is of bump type: K ++ [bump(p), (e0+1, b, 0), (e0+2, 0, 0)]
for b = 1..7 (g = bump(p) is the bump child of p, r = (e0+1, b, 0), x = (e0+2, 0, 0)); also with one more column
(e0+2, c, d) between r and x replaced by nothing.  Only standard matrices below SRO are tested.
Reports S3 (exact Lhd, n = 2, 3), whether the drop at r is weak, the sum-level fact and the component form."""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds')
from common import *
from resid import comp_form, init, last
BASES = {
 'HUAC32': [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 0), (3, 2, 1), (4, 2, 1), (5, 2, 0), (3, 2, 1), (4, 2, 0), (5, 3, 1), (6, 3, 1), (7, 2, 0), (6, 3, 0), (7, 4, 1), (8, 4, 1), (9, 2, 0), (8, 4, 0), (9, 5, 1), (10, 5, 1), (7, 4, 1), (8, 4, 1), (8, 4, 0), (9, 5, 1), (10, 5, 1), (11, 2, 0), (10, 5, 0), (11, 6, 1)],
 'Abs39': [(0,0,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,0),(3,2,1),(4,2,1),(5,2,0),(3,2,1),(4,2,1),(5,1,0),(6,2,1),(7,2,1),(8,2,0),(6,2,1),(7,2,1),(8,1,0),(9,2,1),(10,2,1),(11,2,0),(9,2,1),(10,2,1),(11,1,0),(12,1,0),(12,1,0),(12,0,0),(13,1,1),(14,1,1),(14,1,1),(10,2,0),(11,3,1),(12,3,1),(13,1,0),(14,1,0),(15,0,0)],
}
cnt = collections.Counter()
def test(M, tag):
    M = [tuple(c) for c in M]; x = len(M) - 1
    if not (M < SRO) or not std(M): cnt['not standard'] += 1; return
    C = Ctx(M)
    if not C.ok: return
    r = C.e.par(0, x); g = C.e.par(0, r) if r is not None else None
    p = C.e.par(0, g) if g is not None else None
    if p is None or not C.e12(p) or M[g] != C.e.bump(p): cnt['standard, not S3'] += 1; return
    T = Ctx(M[:x])
    strong = lhd(T.o(r), C.o(r))
    cnt['S3 configuration, drop at r %s' % ('strong' if strong else 'weak')] += 1
    res = []
    for n in (2, 3):
        CN = Ctx(expand(M, n))
        res.append(lhd(CN.v(p), C.v(p)) if CN.ok else None)
    line = '%s len %d r=%s strong=%s S3=%s' % (tag, len(M), M[r], strong, res)
    if not strong:
        o = C.o(r); omid = (o[0], init(o[1]), Z); ot = T.o(r)
        sm = lhd(app(omid, ot), o)
        cf = comp_form(ot[0], C.v(r)) if (ot[1] == Z and ot[2] == Z) else None
        line += ' sum=%s comp=%s' % (sm, cf)
        cnt['weak: S3 %s, sum %s, comp %s' % (res, sm, cf)] += 1
        print(line, mstr(M[-6:]))
    if any(v is False for v in res): print('S3 FAILS', mstr(M))
for name, M0 in BASES.items():
    for k in range(3, len(M0) + 1):
        p = M0[k - 1]
        if p[1] == 0 or p[2] == 0: continue
        gcol = (p[0] + 1, p[1], 1)
        for b in range(1, 8):
            test(M0[:k] + [gcol, (p[0] + 2, b, 0), (p[0] + 3, 0, 0)], name)
            for c in range(1, 8):
                test(M0[:k] + [gcol, (p[0] + 2, b, 0), (p[0] + 3, c, 0), (p[0] + 4, 0, 0)], name)
                test(M0[:k] + [gcol, (p[0] + 2, b, 1), (p[0] + 3, c, 0), (p[0] + 4, 0, 0)], name)
for k_, v in sorted(cnt.items()): print(v, k_)
