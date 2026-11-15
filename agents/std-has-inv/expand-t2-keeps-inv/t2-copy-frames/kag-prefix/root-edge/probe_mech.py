"""probe_mech: why no copy frame has a level u < w at the steps that lose a summand (class 0 < w < V, upgrade case).
Per step of the class, for n = 2 and n = 3 (P = M[n-1]):
  lost = a summand of V is lost in V' = qnS;  lostbig = a lost summand is >= eps_0 and not a summand of w;
  cnt  = q is a counted child of r in P;
  rlev = the column r has a path level in P (the frame of r in its row-0 parent rewrites, ...);
  the lowest level of a copy frame against w: none / >w / =w / <w."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'v-dom'))
from common import *
EPS0 = (Z, (ONE, Z, Z), Z)
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    VM = C.v(r); q = C.e.par(0, x)
    if q is None or q == r: return cnt, ex
    X = sumN([ONE] + [C.bumpTerm(q, j) for j in C.ch(q) if j < x])
    V2 = Y.sf(Y.add(VM, Y.omega(X))); W = last(V2); w = W[0]
    if w == Z or w == VM: return cnt, ex
    sV, sV2, sw = summ(VM), summ(V2), summ(w)
    lost = [s for s in sV if s not in sV2]
    big = [s for s in lost if not lt(s, EPS0) and s not in sw]
    kind = 'lostbig' if big else ('lost' if lost else 'nolost')
    for n in (2, 3):
        P = [tuple(cc) for cc in trio.expand([list(cc) for cc in M], n - 1)]
        CP = Ctx(P)
        if not CP.ok: continue
        _, pP = frames(CP)
        qc = q in CP.CL(r)
        rlev = bool(pP[r])
        lv = set()
        for CN, CP2, V, V2n, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            lv.update(us)
        if not lv: low = 'no frame'
        else:
            m = min(lv, key=lambda t: (0 if lt(t, w) else (1 if t == w else 2)))
            low = 'u<w' if lt(m, w) else ('u=w' if m == w else 'u>w')
        note('n=%d %s | q counted at r: %s | r has a path level: %s | lowest level: %s' % (n, kind, qc, rlev, low))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
