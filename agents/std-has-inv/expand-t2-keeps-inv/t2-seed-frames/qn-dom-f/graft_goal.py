"""The goal itself on the grafted standard matrices of graft3_matrices.txt: eval(M[n]) < eval(M) and standard form of
the values (isOT of every o and v, and of eval), for n = 0..3 (Ytosk's evaluator as in the other probes).
usage: python3 graft_goal.py graft3_matrices.txt"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qn6 import *
from probe_inv3_prefix import isOT
from qnshow import parse
import trio
def work(line):
    M = parse(line.strip()); cnt = collections.Counter(); ex = {}
    C = Ctx(M)
    if not C.ok: cnt['M: eval fail'] += 1; return cnt, ex
    vM = C.e.value(); cnt['M'] += 1
    if not (isOT(vM) and all(isOT(C.o(i)) and isOT(C.v(i)) for i in range(len(M)))): cnt['M: a value is not in standard form'] += 1
    for n in range(4):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['M[%d]: eval fail' % n] += 1; continue
        vN = CN.e.value(); cnt['M[n]'] += 1
        if not lt(vN, vM): cnt['eval(M[n]) < eval(M) FAILS'] += 1; ex.setdefault('order', (len(M), line.strip(), n))
        if not (isOT(vN) and all(isOT(CN.o(i)) and isOT(CN.v(i)) for i in range(len(N)))):
            cnt['M[n]: a value is not in standard form'] += 1; ex.setdefault('ot', (len(M), line.strip(), n))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    lines = [l for l in open(sys.argv[1]).read().split('\n') if l.strip()]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for c, e in pool.imap_unordered(work, lines, chunksize=25):
            tot.update(c)
            for k, v in e.items(): exs.setdefault(k, v)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
