"""c1-arg-chain (2026-12-11): the last frame (c, b) of the chain ArgChZ with P_1(b) != c, in more detail than
probe_x1upg.py.  b upgrades to k (upg(b) = k).  Counted: the depth of the frame (c = r is depth 0); whether k = b + 1;
whether k = q, k = c0 (the last counted child of r), k = c; whether P_1(b) = r; whether c0 upgrades; v along the chain
(v(r) <= v(c0) <= ... <= v(c)); v(k) against v(c0) and v(c).
usage: nice -n 15 python3 probe_x1upg2.py SET.pkl [NPROC]"""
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
    c = r; chain = [r]; depth = 0
    while True:
        cl = C.CL(c)
        if not cl: break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b)
        if not (lt(B, oM[1]) and lt((V, Z, Z), oM)):
            if C.e.par(1, b) != c:
                k = C.upg(b)
                mono = all(le(C.v(chain[t]), C.v(chain[t + 1])) for t in range(len(chain) - 1))
                key = ('depth %d; k=b+1 %s; k=q %s; k=c0 %s; k=c %s; P1(b)=r %s; mono %s; v(k)<=v(c0) %s; v(k)<=v(c) %s'
                       % (min(depth, 2), k == b + 1, k == q, k == c0, k == c, C.e.par(1, b) == r, mono,
                          k is not None and le(C.v(k), C.v(c0)), k is not None and le(C.v(k), C.v(c))))
                cnt[key] += 1
                if k != q and k != c0 and len(ex) < 2:
                    ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'q', q, 'c0', c0, 'c', c, 'b', b, 'k', k))
            break
        depth += 1; c = b; chain.append(c)
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = []
    with Pool(npr) as pool:
        for cc, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(cc); exs.extend(e)
    for kk, v in sorted(tot.items()): print(v, kk)
    for e in sorted(exs)[:3]: print('EX', e)
