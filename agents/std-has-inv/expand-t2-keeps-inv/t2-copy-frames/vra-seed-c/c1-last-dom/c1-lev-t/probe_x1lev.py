"""c1-lev-t (2026-12-11): the last frame (c, b) of the chain ArgChZ (probe_x1z.py), where the step of b does not
rewrite in M.  Counted: whether v_T(b) = v_M(b); v(c) against v_T(b), v_M(b); whether P_1(b) = c; v(c) against
v(P_1 b); whether row 2 of b is nonzero; whether b upgrades; and, at the frames with both arguments high (tt), whether pre is empty.
usage: nice -n 15 python3 probe_x1lev.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT, high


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
        if not (lt(B, oM[1]) and lt((V, Z, Z), oM)):
            p1 = C.e.par(1, b)
            k = 'nn: vT=vM %s; V vs vT %s, vM %s; P1(b)=c %s; V vs v(P1 b) %s; row2(b)>0 %s' % (
                CT.v(b) == C.v(b), cmp(V, CT.v(b)), cmp(V, C.v(b)), p1 == c,
                cmp(V, C.v(p1)) if p1 is not None else '-', M[b][2] > 0) + '; upg(b) %s' % (C.upg(b) is not None)
            cnt[k] += 1
            if CT.v(b) != C.v(b) and lt(V, C.v(b)) and not lt(V, CT.v(b)): ex.append((len(M), str(M), c, b))
            break
        if high(oT[1], s) and high(oM[1], s):
            cnt['tt both high: pre empty %s' % (pre == [])] += 1
        c = b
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
    exs.sort()
    for e in exs[:5]: print('EX', e)
