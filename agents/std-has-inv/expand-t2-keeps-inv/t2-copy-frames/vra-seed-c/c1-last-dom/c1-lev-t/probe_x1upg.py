"""c1-lev-t (2026-12-11): the last frame (c, b) of the chain ArgChZ (probe_x1z.py) with P_1(b) ≠ c.  Counted: whether b
upgrades to k = q, whether P_1(k) = r and k is a child of r, and v(b) ≤ v(k) ≤ v(c₀) ≤ v(c), where c₀ is the last
counted child of r (the first frame of the chain); in every C1 matrix with c₀, whether v(q) ≤ v(c₀).  Examples with
k ≠ q are printed.
usage: nice -n 15 python3 probe_x1upg.py SET.pkl"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT
def le(a, b): return a == b or lt(a, b)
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
    c0 = clM[-1] if clM else None
    c = r; vs = []
    while True:
        cl = C.CL(c)
        if not cl: break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b)
        if not (lt(B, oM[1]) and lt((V, Z, Z), oM)):
            p1 = C.e.par(1, b)
            if p1 != c:
                k = C.upg(b)
                key = 'k=q %s; P1(k)=r %s; k child of r %s; v(b)<=v(k) %s; v(k)<=v(c0) %s; v(c0)<=v(c) %s; v(q)<=v(c0) %s' % (
                    k == q, k is not None and C.e.par(1, k) == r, k is not None and C.e.par(0, k) == r,
                    k is not None and le(C.v(b), C.v(k)), k is not None and le(C.v(k), C.v(c0)),
                    le(C.v(c0), C.v(c)), le(C.v(q), C.v(c0)))
                cnt[key] += 1
                if k != q and len(ex) < 2: ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'q', q, 'c0', c0, 'c', c, 'b', b, 'k', k))
            break
        vs.append(V)
        c = b
    # v along the chain non-decreasing and v(q) vs v(c0) in every C1 matrix
    if c0 is not None:
        cnt['all C1 with c0: v(q)<=v(c0) %s' % le(C.v(q), C.v(c0))] += 1
    return cnt, ex
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); exs = []
    with Pool(3) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=200): tot.update(c); exs.extend(e)
    print(sys.argv[1].split('/')[-1])
    for k, v in sorted(tot.items()): print(v, k)
    for e in sorted(exs)[:3]: print('EX', e)
