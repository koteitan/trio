"""c1-lev-t (2026-12-11): the last frame (c, b) of the chain of ArgChM (probe_x1chain.py) in case nn with the argument of
o_T(b) equal to 0.  There the field of ArgChM asks o_T(b) ⊴ o_M(b); by lhdE_oq_v it follows from v_T(b) ⊴ v_M(b), the
strong side of PV2.  Counted per C1 matrix with such an end: v_T(b) vs v_M(b) (equal / <| / neither), the argument of
o_M(b) zero or not, and whether b has counted children in T and in M.
usage: nice -n 15 python3 probe_x1nn0.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
import probe_x1chain as PC
from probe_x1chain import Ctx, Z, lt, spa, sumN, LE, SROT, high, low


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
    cnt['C1 matrices'] += 1
    c = r
    while True:
        cl = C.CL(c)
        if not cl: return cnt, ex
        Lc = cl[:-1]; c0 = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in Lc]))
        oT = CT.o(c0); oM = C.o(c0); psV = (V, Z, Z)
        tT = lt(B, oT[1]) and lt(psV, oT); tM = lt(B, oM[1]) and lt(psV, oM)
        if tT and tM and oT[0] == oM[0] and high(oM[1], oM[0]) and high(oT[1], oT[0]):
            c = c0; continue
        break
    if tT or tM or oT[1] != Z: return cnt, ex
    cnt['nn with arg 0'] += 1
    vT = CT.v(c0); vM = C.v(c0)
    rel = 'equal' if vT == vM else ('<|' if LE.lhd(vT, vM) else ('<' if lt(vT, vM) else 'neither'))
    cnt['nn0: v_T(b) vs v_M(b): %s' % rel] += 1
    cnt['nn0: arg of o_M(b) zero: %s' % (oM[1] == Z)] += 1
    cnt['nn0: CL_T(b) empty: %s, CL_M(b) empty: %s' % (not CT.CL(c0), not C.CL(c0))] += 1
    cnt['nn0: b is a child of r: %s' % (c == r)] += 1
    if rel not in ('<|', 'equal'):
        ex.append((len(M), str(M), c, c0, PC.T(vT), PC.T(vM)))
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
    exs.sort(key=lambda e: (e[0], e[1]))
    for e in exs[:12]: print('EX', e)
