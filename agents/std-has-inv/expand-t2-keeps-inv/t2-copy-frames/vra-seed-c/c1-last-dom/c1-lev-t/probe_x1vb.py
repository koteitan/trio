"""c1-lev-t (2026-12-11): why v_T(b) <| v_M(b) at the last frame of case nn with argument 0 (probe_x1nn0.py).
v(b) = vRhs: entry_1(b) = 0 -> 0; entry_2(b) = 0 -> v(P_1 b) + (last v(k) if upg(b) = k else 1);
else v(P_1 b) + omega(1 + sum of bumpTerm over the children of b).  Counted: the branch, whether P_1(b), upg(b) and
v(P_1 b) agree in T and M, whether v(upg b) agrees, and where upg(b) lies relative to q and x.
usage: nice -n 15 python3 probe_x1vb.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
import probe_x1chain as PC
from probe_x1chain import Ctx, Z, lt, spa, sumN, LE, SROT, high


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
        if not cl: return cnt, ex
        Lc = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in Lc]))
        oT = CT.o(b); oM = C.o(b); psV = (V, Z, Z)
        tT = lt(B, oT[1]) and lt(psV, oT); tM = lt(B, oM[1]) and lt(psV, oM)
        if tT and tM and oT[0] == oM[0] and high(oM[1], oM[0]) and high(oT[1], oT[0]):
            c = b; continue
        break
    if tT or tM or oT[1] != Z: return cnt, ex
    cnt['nn0 cases'] += 1
    e1, e2 = M[b][1], M[b][2]
    br = 'e1=0' if e1 == 0 else ('e2=0' if e2 == 0 else 'e2>0')
    cnt['branch %s' % br] += 1
    pT, pM = CT.e.par(1, b), C.e.par(1, b)
    cnt['%s: P_1(b) same %s, v(P_1 b) same %s' % (br, pT == pM, (CT.v(pT) if pT is not None else Z) == (C.v(pM) if pM is not None else Z))] += 1
    if br == 'e2=0':
        uT, uM = CT.upg(b), C.upg(b)
        where = lambda k: 'none' if k is None else ('x' if k == x else ('in subtree of q' if q < k < x else ('<q' if k < q else '?')))
        cnt['e2=0: upg_T(b) %s, upg_M(b) %s' % (where(uT), where(uM))] += 1
        if uT is not None and uT == uM:
            cnt['e2=0: same upg, v(upg) same %s' % (CT.v(uT) == C.v(uM))] += 1
        if len(ex) < 3: ex.append((len(M), str(M), r, q, b, uT, uM))
    elif br == 'e2>0':
        bt = [(CT.bumpTerm(b, j) == C.bumpTerm(b, j)) for j in C.ch(b)]
        cnt['e2>0: children same %s, all bump terms same %s' % (CT.ch(b) == C.ch(b), all(bt))] += 1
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
    for e in exs[:6]: print('EX', e)
