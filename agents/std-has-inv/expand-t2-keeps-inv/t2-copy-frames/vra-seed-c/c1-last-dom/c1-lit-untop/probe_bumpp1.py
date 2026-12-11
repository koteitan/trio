"""c1-untop-path (2026-12-11): the candidate row rule BumpP1 for standard matrices: if a column w has a bump child
(a row-0 child c with col c = (e0 w + 1, e1 w, 1)), then m = P_1(w) has row 2 equal to 1 or row 1 equal to 0.
(Equivalently: P_2(w) = P_1(w) only when row 1 of P_1(w) is 0.)  With it, an uncounted non-bump link p -> a on the path
from an untopped c0 to q - 1 is impossible: P_1(a) = p, e2 p = 0, a has a bump child, so e1 p = 0, but e1 p > e1 r.
Counts every bump child in every matrix of the family (prefix-closed sets cover the prefixes).
usage: nice -n 15 python3 probe_bumpp1.py FAMILY.pkl NPROC"""
import sys, pickle, collections
from multiprocessing import Pool


def par0(M, c):
    for p in range(c - 1, -1, -1):
        if M[p][0] < M[c][0]:
            return p
    return None


def par1(M, c):
    p = par0(M, c)
    while p is not None:
        if M[p][1] < M[c][1]:
            return p
        p = par0(M, p)
    return None


def measure(batch):
    cnt = collections.Counter()
    ex = {}
    for M in batch:
        M = [tuple(c) for c in M]
        for c in range(1, len(M)):
            w = par0(M, c)
            if w is None:
                continue
            if M[c] != (M[w][0] + 1, M[w][1], 1):
                continue
            m = par1(M, w)
            if m is None:
                k = 'bump child, P_1(w) none (e1 w = %d)' % M[w][1]
            else:
                ok = M[m][2] == 1 or M[m][1] == 0
                k = 'bump child: rule %s (e2 P1(w) = %d, e1 P1(w) = %d)' % (ok, M[m][2], min(M[m][1], 2))
            cnt[k] += 1
            if k not in ex or len(M) < len(ex[k]):
                ex[k] = M
    return cnt, ex


if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter()
    best = {}
    with Pool(int(sys.argv[2])) as pool:
        for c, e in pool.imap_unordered(measure, [data[i:i + 2000] for i in range(0, len(data), 2000)]):
            tot.update(c)
            for k, v in e.items():
                if k not in best or len(v) < len(best[k]):
                    best[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()):
        print(v, k)
    for k, v in sorted(best.items()):
        print('EX', k, ''.join('(%d,%d,%d)' % tuple(c) for c in v))
    print('exit=0')
