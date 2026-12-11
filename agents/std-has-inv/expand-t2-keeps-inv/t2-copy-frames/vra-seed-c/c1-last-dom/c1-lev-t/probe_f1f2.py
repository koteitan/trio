"""c1-arg-chain (2026-12-11): two candidate facts behind the level field of ArgChZ2.
F1 (every standard matrix): a counted child b of a column c with row 2 of b nonzero has P_1(b) = c.
F2 (case C1): every column b in the subtree of c0 (the last counted child of r) with upg(b) = k has v(k) <= v(c0);
also counted: k = q, k a row-0 ancestor of b, k = b + 1.
Also at the depth-0 frame (c = r, b = c0): whether P_1(c0) = r.
usage: nice -n 15 python3 probe_f1f2.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, SROT


def le(a, b): return a == b or lt(a, b)


def anc0(C, a, b):
    while b is not None:
        if a == b: return True
        b = C.e.par(0, b)
    return False


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    if not M < SROT or len(M) < 2: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for c in range(len(M)):
        for b in C.CL(c):
            if M[b][2] != 0:
                ok = C.e.par(1, b) == c
                cnt['F1: counted child with row 2 nonzero, P_1(b) = c %s' % ok] += 1
                if not ok and len(ex) < 2: ex.append(('F1', len(M), ''.join('(%d,%d,%d)' % t for t in M), c, b))
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if clM and clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    if not clM: return cnt, ex
    c0 = clM[-1]
    cnt['C1 with c0: P_1(c0) = r %s' % (C.e.par(1, c0) == r)] += 1
    for b in range(c0, x):
        if not anc0(C, c0, b): continue
        k = C.upg(b)
        if k is None: continue
        ok = le(C.v(k), C.v(c0))
        cnt['F2: v(k) <= v(c0) %s; k=q %s; k anc b %s; k=b+1 %s; b=c0 %s' % (ok, k == q, anc0(C, k, b), k == b + 1, b == c0)] += 1
        if not ok and len(ex) < 4: ex.append(('F2', len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'q', q, 'c0', c0, 'b', b, 'k', k))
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
