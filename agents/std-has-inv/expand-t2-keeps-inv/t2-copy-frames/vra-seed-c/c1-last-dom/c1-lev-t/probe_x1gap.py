"""c1-drop-abs (2026-12-11): at the columns i != q of a C1 matrix (rows 1 and 2 nonzero) whose bump term changes in the
drop T = M.take x, how the summands of v(P_1 i) lie against bumpW_T(i) and bumpW_M(i).  Counted: whether i is a row-0
ancestor of q, whether i < q, the last bump child j of i and its last child k, whether k is a row-0 ancestor of q or q
itself; each summand of v(P_1 i): nonzero subscript, below ω^2, below bumpW_T, between, or with subscript 0 and at
least bumpW_M; examples printed with the terms.
usage: nice -n 15 python3 probe_x1gap.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, SROT, T
from probe_inv3_prefix import summ


def anc0(C, a, b):
    while b is not None:
        if a == b: return True
        b = C.e.par(0, b)
    return False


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
    for i in range(x):
        if i == q or M[i][1] == 0 or M[i][2] == 0: continue
        wT, wM = CT.bumpW(i), C.bumpW(i)
        if wT == wM: continue
        m = C.e.par(1, i)
        V = C.v(m) if m is not None else Z
        if V == Z: continue
        ss = summ(V)
        cat = 'below' if all(lt(s, wT) for s in ss) else 'above'
        kids = [c for c in range(i + 1, len(M)) if C.e.par(0, c) == i]
        j = kids[-1] if kids else None
        kj = [c for c in range(len(M)) if j is not None and C.e.par(0, c) == j]
        k = kj[-1] if kj else None
        key = '%s: i anc q %s; k = q %s; k anc q %s; vT(i) = vM(i) %s' % (
            cat, anc0(C, i, q), k == q, k is not None and anc0(C, k, q), CT.v(i) == C.v(i))
        cnt[key] += 1
        psi02 = (Z, (Z, Z, (Z, Z, Z)), Z)
        for s in ss:
            sc = ('sub != 0' if s[0] != Z else 'below w^2' if lt(s, psi02) else 'below wT' if lt(s, wT)
                  else 'between' if lt(s, wM) else 'sub 0, at least wM')
            cnt['summand: %s' % sc] += 1
        if len([e for e in ex if e[0] == cat]) < 2:
            ex.append((cat, len(M), ''.join('(%d,%d,%d)' % t for t in M), 'i', i, 'm', m, 'q', q, 'j', j, 'k', k,
                       'V', T(V), 'wT', T(wT), 'wM', T(wM)))
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = []
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(c); exs.extend(e)
    for kk, v in sorted(tot.items()): print(v, kk)
    for cat in ['below', 'above']:
        for e in sorted([e for e in exs if e[0] == cat], key=lambda e: e[1])[:3]: print('EX', e)
