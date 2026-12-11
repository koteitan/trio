"""c1-arg-chain (2026-12-11): is the field B < arg(b) a property of every standard matrix?  Over every matrix N of a set
(below SRO) and every column c with CL(c) = pre ++ [b], pre nonempty: whether the columns of pre equal that of b,
whether arg(b) is high (all summands >= Omega_{v(b)+1}), and whether B = spArg(v(c), 0, sum o(pre)) < arg(b).  Prints
the smallest matrices where arg(b) is high and B >= arg(b).
usage: nice -n 15 python3 probe_ttBgen.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT, high, T
from probe_x1ttB2 import mstr


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    if not M < SROT: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for c in range(len(M)):
        cl = C.CL(c)
        if len(cl) < 2: continue
        pre = cl[:-1]; b = cl[-1]
        ob = C.o(b)
        if not high(ob[1], ob[0]) or ob[1] == Z: continue
        B = spa(C.v(c), sumN([C.o(d) for d in pre]))
        same = all(M[d] == M[b] for d in pre)
        ok = lt(B, ob[1])
        key = 'pre with the column of b %s; B < arg(b) %s' % (same, ok)
        cnt[key] += 1
        if not ok and same and len(ex) < 2:
            ex.append((len(M), mstr(M), 'c', c, 'pre', pre, 'b', b, 'B', T(B), 'arg(b)', T(ob[1])))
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
    for e in sorted(exs, key=lambda e: (e[0], e[1]))[:4]: print('EX', e)
