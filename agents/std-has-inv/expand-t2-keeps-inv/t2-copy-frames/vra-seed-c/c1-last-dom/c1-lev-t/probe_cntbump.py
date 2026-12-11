"""c1-arg-chain (2026-12-11): a general check on standard matrices, independent of D: a column i with row 1 nonzero,
row 2 equal to 1, counted at its row-0 parent p (col i != bump p, not an upgrade target that is topped) and whose last
child is a bump child: is e1(i) > e1(p) (so P_1(i) = p)?  Counted by row 2 of p and the comparison of e1(i) with e1(p).
usage: nice -n 15 python3 probe_cntbump.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, SROT


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    if not M < SROT: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for i in range(1, len(M)):
        if M[i][1] == 0 or M[i][2] != 1: continue
        p = C.e.par(0, i)
        if p is None or not C.counted(p, i): continue
        ch = C.ch(i)
        if not ch or M[ch[-1]] != C.e.bump(i): continue
        rel = '>' if M[i][1] > M[p][1] else '=' if M[i][1] == M[p][1] else '<'
        key = 'row2(p) %d; e1(i) %s e1(p); P_1(i) = p %s' % (M[p][2], rel, C.e.par(1, i) == p)
        cnt[key] += 1
        if rel != '>' and len(ex) < 3:
            ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'p', p, 'i', i))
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
