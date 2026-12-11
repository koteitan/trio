"""c1-arg-chain (2026-12-11): the shape of D = DepS M {v(q)} (the false part) in case C1, at every column, not only at
the stop of the chain.  For each column i != q of D: the rule (vpar / vupg -> q / vupg -> other / vbump), whether
P_1(i) = P_0(i), row 2 of i, and for vupg -> other whether the target is i + 1.  Examples printed.
usage: nice -n 15 python3 probe_x1Dshape.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, SROT
from probe_x1stopDep import deps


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
    Df, Dt, rule = deps(C, M, q)
    for i in sorted(Df):
        if i == q: continue
        p0 = C.e.par(0, i); p1 = C.e.par(1, i); rl = rule[i]
        if rl.startswith('vupg->other'):
            k = C.upg(i); rl = 'vupg->other, target i + 1 %s' % (k == i + 1)
        key = 'rule %s; P_1(i) = P_0(i) %s; P_1(i) = r %s; row2(i) %d; i = q - 1 %s' % (rl, p1 == p0, p1 == r, M[i][2], i == q - 1)
        cnt[key] += 1
        if rl == 'vbump' and p1 != p0 and len(ex) < 3:
            ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'q', q, 'i', i))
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
