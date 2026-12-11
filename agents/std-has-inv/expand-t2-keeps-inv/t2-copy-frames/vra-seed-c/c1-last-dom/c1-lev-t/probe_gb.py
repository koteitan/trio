"""c1-lev-t (2026-12-11): a common form GB of the two C1 leaves.  In a C1 matrix M (as probe_x1ttB2: x last, r = P_2(x),
q = P_0(x) != r, q not the last counted child of r, upg(x - 1) = none), T = M.take x.  For every column e < x with rows
1 and 2 nonzero, e != q (proved at q), whose bump term changes (bumpW_T(e) != bumpW_M(e)), and every column a < e with v_T(a) = v_M(a), and
every summand s of v(a): if s < bumpW_M(e) then s < bumpW_T(e) (GB).  Counted by whether a = P_1(e), a is a row-0
ancestor of e, or other; failures printed (smallest first).
usage: nice -n 15 python3 probe_gb.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, SROT, T
from probe_x1ttB2 import mstr


def summ(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out


def anc(C, a, b):
    while b is not None and b > a: b = C.e.par(0, b)
    return b == a


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SROT: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    cl = C.CL(r)
    if cl and cl[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    cnt['C1 matrices'] += 1
    for e in range(x):
        if M[e][1] == 0 or M[e][2] == 0: continue
        wT, wM = CT.bumpW(e), C.bumpW(e)
        if wT == wM or e == q: continue
        p1 = C.e.par(1, e)
        for a in range(e):
            if CT.v(a) != C.v(a): continue
            kind = 'a = P_1(e)' if a == p1 else ('a a row-0 ancestor of e' if anc(C, a, e) else 'other a')
            for s in summ(C.v(a)):
                if not lt(s, wM): continue
                ok = lt(s, wT)
                key = 'GB %s; %s' % (ok, kind)
                cnt[key] += 1
                if not ok and (key not in ex or len(M) < ex[key][0]):
                    ex[key] = (len(M), mstr(M), 'e', e, 'a', a, 'q', q, 's', T(s), 'bumpW_T', T(wT), 'bumpW_M', T(wM))
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = {}
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=100):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k in sorted(exs): print('EX', exs[k])
