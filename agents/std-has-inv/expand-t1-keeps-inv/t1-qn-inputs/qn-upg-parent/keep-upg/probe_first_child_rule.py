"""keep-upg (2026-11-20): the structural rule for the case (B) of KeepShapeR.  For every column p with row 2 zero and
its first child c with row 1 equal to that of p: the largest row 1 of a child of c, against row 1 of c.  Also the same
for a later child c of p (for comparison).
usage: nice -n 15 python3 probe_first_child_rule.py FAMILY.pkl NPROC"""
import sys, pickle, collections
from multiprocessing import Pool
def kids(M):
    ch = [[] for _ in M]
    for c in range(1, len(M)):
        for p in range(c - 1, -1, -1):
            if M[p][0] < M[c][0]: ch[p].append(c); break
    return ch
def measure(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        ch = kids(M)
        for p in range(len(M)):
            if M[p][2] != 0: continue
            for j, c in enumerate(ch[p]):
                if M[c][1] != M[p][1]: continue
                mx = max((M[d][1] for d in ch[c]), default=None)
                rel = 'no child' if mx is None else ('child row1 > row1 c' if mx > M[c][1] else 'children row1 <= row1 c')
                k = '%s child c of p (row 2 of p 0, row 1 equal): %s' % ('first' if j == 0 else 'later', rel)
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
