"""c1-lev-t (2026-12-11): in case C1, at which columns i < x does the drop keep the strong relation
o_T(i) ⊴ o_M(i) and v_T(i) ⊴ v_M(i) (T = M.take x)?  The drop relations PO and PV2 allow a weak alternative
(o_T(i) = ψ_{w'}(0), w' < w); the field nn of C1ArgChY needs v_T(b) ⊴ v_M(b) at a last counted child b.
Counted per column: the relation of o and of v (equal / <| / not ⊴), and for the columns where one is not ⊴:
whether i = q, i < q or i > q, whether i is an ancestor of q (row 0), whether i lies on the chain of last counted
children from r, whether upg(i) = q.
usage: nice -n 15 python3 probe_x1strong.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
import probe_x1chain as PC
from probe_x1chain import Ctx, Z, lt, spa, sumN, LE, SROT


def rel(a, b):
    return 'eq' if a == b else ('<|' if LE.lhd(a, b) else 'not')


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
    anc = set(); a = q
    while a is not None: anc.add(a); a = C.e.par(0, a)
    chain = set(); c = r
    while True:
        cl = C.CL(c)
        if not cl: break
        c = cl[-1]; chain.add(c)
    bad = False
    for i in range(x):
        ro = rel(CT.o(i), C.o(i)); rv = rel(CT.v(i), C.v(i))
        cnt['o %s, v %s' % (ro, rv)] += 1
        if ro == 'not' or rv == 'not':
            pos = 'q' if i == q else ('i<q' if i < q else 'i>q')
            cnt['not ⊴ (o %s, v %s): %s, ancestor of q %s, on the chain %s, upg(i)=q %s' % (
                ro, rv, pos, i in anc, i in chain, C.upg(i) == q)] += 1
            if i != q: bad = True
    if bad: ex.append((len(M), str(M), r, q))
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
    for e in exs[:8]: print('EX', e)
