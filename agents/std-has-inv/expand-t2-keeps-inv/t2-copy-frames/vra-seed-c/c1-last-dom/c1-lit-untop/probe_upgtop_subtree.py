"""c1-untop-path (2026-11-20): for the second part of C1UntopPath.  For every column a that is an upgrade target, topped,
and has children: the smallest row 1 in the subtree of a below a, against row 1 of a (and against row 1 of P_0(a)).
usage: nice -n 15 python3 probe_upgtop_subtree.py FAMILY.pkl NPROC"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def measure(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        M = [tuple(c) for c in M]
        if not M < SROT: continue
        C = Ctx(M)
        if not C.ok: continue
        for a in range(len(M)):
            if a not in C.e.upgs or not C.e.topped(a) or not C.ch(a): continue
            end = a + 1
            while end < len(M) and M[end][0] > M[a][0]: end += 1
            mn = min(M[d][1] for d in range(a + 1, end))
            p = C.e.par(0, a)
            k = 'upgrade target, topped, with children: min row 1 below a %s row 1 of a; %s row 1 of P_0(a)' % (
                '>=' if mn >= M[a][1] else '<', ('>' if mn > M[p][1] else ('=' if mn == M[p][1] else '<')) if p is not None else 'no parent')
            cnt[k] += 1
            if k not in ex or len(M) < len(ex[k]): ex[k] = M
    return cnt, ex
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2])) as pool:
        for c, e in pool.imap_unordered(measure, [data[i:i + 500] for i in range(0, len(data), 500)]):
            tot.update(c)
            for k, v in e.items():
                if k not in best or len(v) < len(best[k]): best[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, ''.join('(%d,%d,%d)' % c for c in v))
    print('exit=0')
