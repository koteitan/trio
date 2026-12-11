"""c1-lev-t (2026-12-11): at each rewriting frame (c, b) of the chain of C1ArgChY3 (probe_x1y3.py), the frame (b, b′)
below it, b′ the last counted child of b, which builds arg(b) = step(s, B_b, v(b′), arg(b′)), s = v(b) (the same in
T and M, since arg_T(b) ≠ 0).  Counted: the kind of (c, b) (lo / hi), whether the step of b′ rewrites in T and in M,
v(b′) against s (in T and M: below / equal / above), and whether o_T(b′), o_M(b′) are high (≥ Ω_{s+1}).
usage: nice -n 15 python3 probe_x1next.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
import probe_x1chain as PC
from probe_x1chain import Ctx, Z, lt, spa, sumN, LE, SROT, high, hipart
from probe_x1y2 import lowpart


def cmp(a, b): return 'eq' if a == b else ('<' if lt(a, b) else '>')


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    if not M < SROT: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if clM and clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    c = r
    while True:
        cl = C.CL(c)
        if not cl: break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b); oT = CT.o(b); s = oM[0]
        if not (lt(B, oM[1]) and lt((V, Z, Z), oM)): break
        yT, yM = oT[1], oM[1]
        kind = 'hi' if high(yT, s) and high(yM, s) else 'lo'
        clb = C.CL(b); b2 = clb[-1]; preb = clb[:-1]
        Bb = spa(s, sumN([C.o(d) for d in preb]))
        o2T, o2M = CT.o(b2), C.o(b2)
        tT = lt(Bb, o2T[1]) and lt((s, Z, Z), o2T); tM = lt(Bb, o2M[1]) and lt((s, Z, Z), o2M)
        om = (PC.app(s, (Z, Z, Z)), Z, Z)
        hT = not lt(o2T, om); hM = not lt(o2M, om)
        key = '%s: (b,b′) rewrites T %s M %s; v(b′) vs s: T %s M %s; o(b′) high T %s M %s' % (
            kind, tT, tM, cmp(o2T[0], s), cmp(o2M[0], s), hT, hM)
        cnt[key] += 1
        if kind == 'hi': c = b; continue
        break
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = []
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(c); exs.extend(e)
    for k, v in sorted(tot.items()): print(v, k)
