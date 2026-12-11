"""c1-lev-t (2026-12-11): the sources of the field nn0 of ArgChZ.  At the last frame (c, b) of the chain (probe_x1z.py)
with arg_T(b) = 0, split by: row 2 of b nonzero (then v(b) = v(P_1 b) + ω^(1 + Σ bump terms)); b upgrades to q
(v(b) = v(q) in T and M); b upgrades to another k (k = c₀, the first frame of the chain, or not); no upgrade
(v(b) = v(P_1 b) + 1).  Counted with whether v_T(b) = v_M(b), and in the upgrade cases whether v_T(k) = v_M(k) and
whether upg is the same in T.
usage: nice -n 15 python3 probe_x1nn0b.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT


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
    c0 = clM[-1] if clM else None
    c = r
    while True:
        cl = C.CL(c)
        if not cl: break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b)
        if not (lt(B, oM[1]) and lt((V, Z, Z), oM)):
            if CT.o(b)[1] != Z: break
            same = CT.v(b) == C.v(b)
            k = C.upg(b)
            if M[b][2] != 0:
                key = 'row2(b) != 0: P_1(b) = c %s, vT = vM %s' % (C.e.par(1, b) == c, same)
            elif k is None:
                key = 'no upgrade: P_1(b) = c %s, vT = vM %s' % (C.e.par(1, b) == c, same)
            else:
                key = 'upgrade to %s: upg_T(b) = k %s, vT(k) = vM(k) %s, vT(b) = vM(b) %s' % (
                    'q' if k == q else ('c0' if k == c0 else 'other'), CT.upg(b) == k,
                    k < x and CT.v(k) == C.v(k), same)
            cnt[key] += 1
            break
        c = b
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter()
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(c)
    for k, v in sorted(tot.items()): print(v, k)
