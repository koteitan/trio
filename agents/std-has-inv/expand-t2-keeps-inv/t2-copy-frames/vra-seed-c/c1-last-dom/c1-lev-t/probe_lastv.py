"""c1-lev-t (2026-12-11): for every column c of a standard matrix M with CL_M(c) = pre ++ [b] (b the last counted
child), is P_1(b) = c or v(b) ≤ v(c)?  Counted separately: the frames where the step of b does not rewrite (nn), and
all frames; the failures are printed.
usage: nice -n 15 python3 probe_lastv.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    if not M < SROT: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for c in range(len(M)):
        cl = C.CL(c)
        if not cl: continue
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b)
        rw = lt(B, oM[1]) and lt((V, Z, Z), oM)
        p1 = C.e.par(1, b)
        ok = p1 == c or not lt(V, C.v(b))
        k = '%s: P1(b)=c %s, ok %s, upg(b) %s, row2(b)>0 %s' % ('rw' if rw else 'nn', p1 == c, ok, C.upg(b) is not None, M[b][2] > 0)
        cnt[k] += 1
        if not ok: ex.append((len(M), str(M), c, b, rw))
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
    exs.sort()
    for e in exs[:6]: print('EX', e)
