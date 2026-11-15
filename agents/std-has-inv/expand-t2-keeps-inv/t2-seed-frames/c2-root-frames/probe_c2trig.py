"""Case C2, the frame of c0 (last counted child of r in M) when it triggers: the high parts of the arguments in M and N,
and the shape of the chain c0 -> ... -> q-1.  Usage: nice -n 15 python3 probe_c2trig.py [mats.json]"""
import sys, os, json, collections
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/codex', R + '/tmp/wf/WfInvX', R + '/tmp/claude']:
    sys.path.insert(0, p)
import audit as A
import trio
from probe_inv3_prefix import Z, ONE, lt, le, isOT, spa, sumN, summ, split, succ, last, app
from lhd_exact import comps, lhd, lhdE
from probe_fdsh import H
import ytosk_eval as Y
SRO = [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0)]
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
here = os.path.dirname(os.path.abspath(__file__))
mats = json.load(open(sys.argv[1] if len(sys.argv) > 1 else here + '/c2mats.json'))
cnt = collections.Counter(); ex = {}
def note(k, M, info=None):
    cnt[k] += 1
    if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
for M in mats:
    M = [tuple(c) for c in M]
    if not M < SRO: continue
    x = len(M) - 1; C = A.ctx(M)
    if not C.ok: continue
    r = C.e.par(2, x); q = C.e.par(0, x); clM = C.CL(r); V = C.v(r)
    Lc0, c0 = clM[:-1], clM[-1]
    # structure
    note('x = bump q: %s' % (M[x] == C.e.bump(q)), M)
    note('P_0(q) = r: %s' % (C.e.par(0, q) == r), M)
    ups = [u for u in range(len(M)) if C.upg(u) == q]
    note('columns upgrading to q: %s' % ['q-1' if u == q - 1 else ('desc of q' if u > q else 'other') for u in ups], M)
    k = C.upg(x - 1)
    note('k = upg(x-1): %s' % ('k < r' if k < r else ('k = r' if k == r else ('k = q' if k == q else 'r < k'))), M)
    # path from q-1 up to c0
    path = []; i = q - 1
    while i is not None and i > c0: path.append(i); i = C.e.par(0, i)
    note('q-1 is a descendant-or-self of c0: %s, depth %d' % (i == c0, len(path)), M)
    kids = [d for d in C.ch(r) if c0 < d < q]
    note('children of r strictly between c0 and q: %d' % len(kids), M)
    note('upg(c0-1) = c0: %s' % (C.upg(c0 - 1) == c0), M)
    N = [tuple(c) for c in trio.expand([list(c) for c in M], 2)]; CN = A.ctx(N)
    oN, oM = CN.o(c0), C.o(c0)
    B = spa(V, sumN([C.o(d) for d in Lc0]))
    tM = lt(B, oM[1]) and lt((V, Z, Z), (oM[0], oM[1], Z))
    tN = lt(B, oN[1]) and lt((V, Z, Z), (oN[0], oN[1], Z))
    if oM[1] != Z:
        note('arg pos: trigger M %s N %s, B = 0: %s' % (tM, tN, B == Z), M)
        th = (succ(oM[0]), Z, Z)
        hM, lM = split(oM[1], th); hN, lN = split(oN[1], th)
        note('arg pos: hi equal %s, hi_M = 0: %s, lo_M = 0: %s, lo_N = 0: %s' % (hM == hN, hM == Z, lM == Z, lN == Z), M)
        note('arg pos: arg-level LhdE(y_N, y_M): %s' % lhdE(oN[1], oM[1]), M)
        if tM and tN:
            note('trig: Lhd(H(s,y_N), H(s,y_M)): %s' % lhd(H(oN[0], oN[1]), H(oM[0], oM[1])), M)
    else:
        note('arg 0: P_1(c0) = r: %s; e2(c0) = %d; upg(c0) %s' % (C.e.par(1, c0) == r, M[c0][2],
             'none' if C.upg(c0) is None else 'some'), M)
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()): print('EX', k, v[:2])
