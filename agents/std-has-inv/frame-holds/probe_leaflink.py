"""frame-holds / frame-leaf: where does the limit leaf Omega_k of a leaf pair come from?

For each leaf pair (s, k) of TP1LeafG at a frame (i, c) of D (last column of type t = 1, q != r):
  link : there is a v call d < x of D with v(d) = k and v(P_1 d) = s  (then k = sf(s + W_d), W_d the bump term of d
         or the last summand of v(upg d): the leaf condition at the seed is the absorption condition AbsDSX / AbsUS
         at d when a summand of s is absorbed, and holds by the sum-prefix shape when none is)
  link2: the same with v(d) = k and v(P_1 d) a column value equal to s through another column (no d found with
         v(P_1 d) = s, but some d with v(d) = k exists)
usage: nice -n 15 python3 probe_leaflink.py SETFILE...   (whole sets; prints counters)
"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_fields as F
from probe_fields import A, ctx, Z, ONE, lt, split, succ, ohole, isSucc, spa, sumN, cpairs

def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter()
    n = len(M)
    if not (M < F.SRO) or n < 2 or M[n - 1][1] == 0 or M[n - 1][2] != 0: return cnt
    C = ctx(M)
    if not C.ok: return cnt
    r0 = C.e.par(1, n - 1)
    if r0 is None or C.e.par(0, n - 1) == r0: return cnt
    D = A._dep(C, n - 1)
    for i in range(n):
        if (True, i) not in D: continue
        vi = C.v(i); cl = C.CL(i)
        for idx, c in enumerate(cl):
            if (True, c) not in D: continue
            o = C.o(c)
            if not o or o[2] != Z: continue
            s, y, _ = o
            B = spa(vi, sumN([C.o(d) for d in cl[:idx]]))
            if B == Z or not lt(B, y) or not lt((vi, Z, Z), (s, y, Z)): continue
            if split(y, (succ(s), Z, Z))[1] != Z or not ohole(y): continue
            for (t1, k) in cpairs(B, y):
                if t1 == s and not isSucc(k) and ohole(k) and lt(s, k):
                    cnt['leaf pairs at D frames'] += 1
                    ds = [d for d in range(n - 1) if (False, d) in D and C.v(d) == k]
                    if any(C.vOpt1(d) == s for d in ds): cnt['link'] += 1
                    elif ds: cnt['link2 (v(d) = k, v(P_1 d) != s)'] += 1
                    else: cnt['no D v call with value k'] += 1
    return cnt

if __name__ == '__main__':
    tot = collections.Counter()
    for f in sys.argv[1:]:
        for M in A.load(f): tot.update(measure(M))
        print(os.path.basename(f), dict(tot), flush=True)
