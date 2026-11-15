"""The fields VSmallRAll and FrameClosed of Inv3V3 at the grafted standard matrices of graft3_matrices.txt and at their
expansions [2] (cex_inv.check: probe_t2vra_esc.qvrat and the exact FrameDom of tools/fdom_exact.py).
usage: python3 graft_inv.py graft3_matrices.txt"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cex_inv as CI
from qnshow import parse
import trio
from multiprocessing import Pool
def work(line):
    M = parse(line.strip()); cnt = collections.Counter(); ex = {}
    r = CI.check(M)
    if r is None: cnt['M: eval fail'] += 1; return cnt, ex
    cnt['M'] += 1
    if r[0]: cnt['M violates VSmallRAll'] += 1
    if r[1]: cnt['M violates FrameClosed'] += 1
    if M[-1][2] != 1: return cnt, ex
    N = [tuple(c) for c in trio.expand([list(c) for c in M], 2)]
    r2 = CI.check(N)
    if r2 is None: cnt['M[2]: eval fail'] += 1; return cnt, ex
    cnt['M[2] (last column of M with row 2 = 1)'] += 1
    if r2[0]: cnt['M[2] violates VSmallRAll'] += 1
    if r2[1]: cnt['M[2] violates FrameClosed'] += 1
    if r2[0] or r2[1]: cnt['M[2] violates one of the two'] += 1
    return cnt, ex
if __name__ == '__main__':
    lines = open(sys.argv[1]).read().split('\n')
    lines = [l for l in lines if l.strip()]
    tot = collections.Counter()
    with Pool(2) as pool:
        for c, e in pool.imap_unordered(work, lines, chunksize=50): tot.update(c)
    for k, v in sorted(tot.items()): print(v, k)
