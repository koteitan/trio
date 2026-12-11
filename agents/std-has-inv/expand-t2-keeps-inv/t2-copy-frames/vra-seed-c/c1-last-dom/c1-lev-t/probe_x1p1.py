"""c1-arg-chain (2026-12-11): is the field of ArgChZ4 (V3C1ArgZ4) at the last frame, "P_1(b) = c, or row 2 of b is 0
and P_1(b) = r", a fact about every frame of the path of last counted children from r, or only about the frame where
the chain stops?  Walks c = r, b = the last counted child of c, c = b, ... to the end, whether or not the frames
rewrite, and counts at every frame: where P_1(b) is (c / r / between r and c / above r), row 2 of b, whether the
frame rewrites in M, and its place: in the chain (before the first frame that does not rewrite), the stop (that
frame), or after the stop; at the stop, whether b = q - 1 (and P_1(q - 1) = r, row 2 of q - 1, upg(q - 1) = q).  Also
over every counted child b (not only the last) of every column c at or below c0.  Examples printed.
usage: nice -n 15 python3 probe_x1p1.py SET.pkl [NPROC]"""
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
    if not clM: return cnt, ex
    c0 = clM[-1]

    def anc(b):
        out = []; a = C.e.par(0, b)
        while a is not None:
            out.append(a); a = C.e.par(0, a)
        return out

    def where(b, c):
        p = C.e.par(1, b)
        if p == c: return 'c'
        if p == r: return 'r'
        A = anc(c)
        if p in A and r in A and A.index(p) < A.index(r): return 'between'
        return 'above'

    c = r; depth = 0; stopped = False
    while True:
        cl = C.CL(c)
        if not cl: break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b)
        rw = lt(B, oM[1]) and lt((V, Z, Z), oM)
        place = 'after the stop' if stopped else ('chain (rewrites)' if rw else 'the stop')
        w = where(b, c)
        ok = w == 'c' or (w == 'r' and M[b][2] == 0)
        cnt['path: %s; P1(b) %s; row2(b) %d; rewrites %s; field %s' % (place, w, M[b][2], rw, ok)] += 1
        if place == 'the stop':
            cnt['the stop: b = q - 1 %s; P1(b) = c %s; P1(q - 1) = r %s; row2(q - 1) %d; upg(q - 1) = q %s' % (
                b == q - 1, w == 'c', C.e.par(1, q - 1) == r, M[q - 1][2], C.upg(q - 1) == q)] += 1
        if not ok and len(ex) < 3:
            ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'path', 'r', r, 'c0', c0, 'c', c, 'b', b,
                       'P1', C.e.par(1, b), 'rw', rw, place))
        if not rw: stopped = True
        c = b; depth += 1
    # every counted child of every column at or below c0
    for cc in range(c0, x):
        if cc != c0 and c0 not in anc(cc): continue
        for b in C.CL(cc):
            w = where(b, cc)
            ok = w == 'c' or (w == 'r' and M[b][2] == 0)
            cnt['all counted children below c0: P1(b) %s; row2(b) %d; field %s' % (w, M[b][2], ok)] += 1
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
    for e in sorted(exs, key=lambda e: e[1])[:4]: print('EX', e)
