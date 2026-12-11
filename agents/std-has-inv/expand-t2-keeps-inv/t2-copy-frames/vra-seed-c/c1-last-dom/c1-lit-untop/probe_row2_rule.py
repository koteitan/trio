"""c1-untop-path (2026-11-20): the rule R2 for standard matrices: if row 1 of a column c equals row 1 of its row-0 parent p,
then row 2 of c is at most row 2 of p.  Counts every column with a parent in every matrix of the family (prefix-closed sets
cover the prefixes).
usage: nice -n 15 python3 probe_row2_rule.py FAMILY.pkl NPROC"""
import sys, pickle, collections
from multiprocessing import Pool
def par0(M, c):
    for p in range(c - 1, -1, -1):
        if M[p][0] < M[c][0]: return p
    return None
def measure(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        for c in range(1, len(M)):
            p = par0(M, c)
            if p is None: continue
            if M[c][1] != M[p][1]: continue
            k = 'e1 c = e1 P0(c): e2 c <= e2 P0(c) %s (e2 c = %d, e2 P0(c) = %d)' % (M[c][2] <= M[p][2], M[c][2], M[p][2])
            cnt[k] += 1
            if k not in ex or len(M) < len(ex[k]): ex[k] = M
    return cnt, ex
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2])) as pool:
        for c, e in pool.imap_unordered(measure, [data[i:i + 2000] for i in range(0, len(data), 2000)]):
            tot.update(c)
            for k, v in e.items():
                if k not in best or len(v) < len(best[k]): best[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, ''.join('(%d,%d,%d)' % tuple(c) for c in v))
    print('exit=0')
