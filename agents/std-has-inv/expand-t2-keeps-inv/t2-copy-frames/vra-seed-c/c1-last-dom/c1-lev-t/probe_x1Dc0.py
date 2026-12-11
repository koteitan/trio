"""c1-arg-chain (2026-12-11): the columns of D = DepS M {v(q)} (false part) in the subtree of c0 (the last counted
child of r), in case C1.  Is q the first column after the subtree of c0 (q - 1 its last column)?  Which columns of the
subtree of c0 are in D(false), with their rule, and are they all equal to q - 1?  For each of them: its depth below
c0 (0 for c0), row 2, whether c0 itself is in D(false), and for vupg -> other whether P_1 = r and whether the target is the first column after the
subtree of c0.
usage: nice -n 15 python3 probe_x1Dc0.py SET.pkl [NPROC]"""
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
    if not clM: return cnt, ex
    c0 = clM[-1]
    def anc(a, i):
        while i is not None and i != a: i = C.e.par(0, i)
        return i == a
    sub = [i for i in range(c0, len(M)) if anc(c0, i)]
    last = max(sub)
    Df, Dt, rule = deps(C, M, q)
    inD = [i for i in sub if i in Df]
    kinds = sorted(set(('q-1' if i == q - 1 else 'other') + ':' + rule[i].split('(')[0] for i in inD))
    key = 'c0 in D(false) %s; q = next after subtree(c0) %s; D(false) in subtree(c0): %s' % (
        c0 in Df, last + 1 == q, ' '.join(kinds) or 'none')
    cnt[key] += 1
    for i in inD:
        dpt = 0; a = i
        while a != c0: a = C.e.par(0, a); dpt += 1
        rl = rule[i].split('(')[0]
        k2 = 'col: c0 in D(false) %s; depth %s; row2 %d; rule %s' % (c0 in Df, min(dpt, 3), M[i][2], rl)
        if rl == 'vupg->other':
            k2 += '; P_1 = r %s; target = last + 1 %s' % (C.e.par(1, i) == r, C.upg(i) == last + 1)
        cnt[k2] += 1
        if M[i][2] == 1 and dpt >= 2 and len(ex) < 6:
            ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'q', q, 'c0', c0, 'deep', i))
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
