"""measure_vdomur: the residual VDomUR of V3ACpVVDom.lean, exactly as in Lean, at the copy frames of T2VRAK
(P = M[n-1], n = 2, 3; r <= i, le1 P r i; CL P i = Lc ++ c :: R; u in LevAt P i, u <= V).
  a* = desc V (size a) a;  A = sub a* V;  h = head A;  s = lev A.
  antecedent: q in summands V', q < h, u < s, not (s = V and q in summands V).
  conclusion: every g in comps u q is <= Omega_{f a*}, <= sh B, or <= some d in comps u (f a*).
Counts: frames*levels, antecedent instances (all, and those with a nonzero component), failures of VDomUR,
and failures of the target VDomU itself (for reference).
usage: CAP=<n> python3 measure_vdomur.py [SET ...]     (CAP=0: the whole set; big sets under flock)"""
from common import *
import time
def descend(V, a):
    while True:
        A = Y.sub(a, V)
        if A and lt(V, A[0]): a = A[0]
        else: return a
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    cnt['t2 matrices'] += 1
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    for n in (2, 3):
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            sB = sh(V, V2, B)
            fa0 = shf(V, V2, a)
            ast = descend(V, a); A = Y.sub(ast, V); fa = shf(V, V2, ast)
            sV = summ(V); sV2 = summ(V2)
            for u in us:
                cnt['frame*level'] += 1
                # the target
                c0 = comps(u, fa0)
                if not all(le(g, (fa0, Z, Z)) or le(g, sB) or any(le(g, d) for d in c0) for g in comps(u, V2)):
                    note('VDomU FAILS', (n, i, cc, T(u)))
                if not A: continue
                h = (A[0], A[1], Z)
                if not lt(u, h[0]): continue
                cfa = None
                for q in sV2:
                    if not lt(q, h): continue
                    if h[0] == V and q in sV: continue
                    cnt['antecedent'] += 1
                    cq = comps(u, q)
                    if any(g != Z for g in cq):
                        note('antecedent with a nonzero component', (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'a*', T(ast), 'q', T(q)))
                    if cfa is None: cfa = comps(u, fa)
                    if not all(le(g, (fa, Z, Z)) or le(g, sB) or any(le(g, d) for d in cfa) for g in cq):
                        note('VDomUR FAILS', (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'a*', T(ast), 'q', T(q)))
    return cnt, ex
if __name__ == '__main__':
    t0 = time.time()
    run(measure)
    print('seconds', round(time.time() - t0))
