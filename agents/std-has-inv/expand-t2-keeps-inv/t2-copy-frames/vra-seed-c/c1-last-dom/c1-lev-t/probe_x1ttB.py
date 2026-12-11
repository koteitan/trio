"""c1-arg-chain (2026-12-11): the frames of the chain ArgChZ2 that rewrite in M with pre nonempty and both arguments
of b high (all summands >= Omega_{s+1}, s = v_M(b)), where the field B_M < arg_T(b) is asked.  Counted: whether B_M
is low (all summands < Omega_{s+1}; then B_M < arg_T(b) as arg_T(b) is high and nonzero), whether B_M < arg_T(b),
v(c) against v(b), whether b is in D (v_T(b) != v_M(b)), whether the frame is the first one (c = r) and whether the
columns of pre equal that of b; examples printed.
usage: nice -n 15 python3 probe_x1ttB.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT, high, low, T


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
        if pre and high(oT[1], s) and high(oM[1], s):
            key = 'first frame (c = r) %s; pre with the column of b %s; B low %s; B < arg_T(b) %s; v(c) < v(b) %s; v_T(b) = v_M(b) %s; arg_T(b) = arg_M(b) %s' % (
                c == r, all(M[d] == M[b] for d in pre), low(B, s), lt(B, oT[1]), lt(V, s), CT.v(b) == C.v(b), oT[1] == oM[1])
            cnt[key] += 1
            if len(ex) < 2:
                ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'c', c, 'b', b, 'pre', pre, 'B', T(B),
                           'argT', T(oT[1]), 'argM', T(oM[1]), 's', T(s)))
        c = b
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
    for e in sorted(exs, key=lambda e: e[0])[:3]: print('EX', e)
