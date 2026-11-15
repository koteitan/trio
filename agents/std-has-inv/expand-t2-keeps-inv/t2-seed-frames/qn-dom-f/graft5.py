"""Second generation of grafts: the bases are prefixes of the expansions M[2] of the grafted matrices of
graft3_matrices.txt (a base as in graft3.py: last column z with e2 = 0, e1 >= 1 inside a bump child j of q, bad root above
r = P_0(q), r with a child before q).  Candidates M1 = A[n][:k] ++ [bump(q)] as in graft3.py, standard by bms -s.
Measured at each standard candidate in the configuration qn: the targets (qn6.measure) and, at every rewriting frame of
M1[2], the present fields VSmallRAll, FrameClosed and the weak candidates VW, FW (graft_weak.check_w).
usage: NB=300 python3 graft5.py graft3_matrices.txt"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import graft3 as G3
from graft3 import *
import graft_weak as GW
from qnshow import parse
from multiprocessing import Pool
def cands(args):
    A, trip = args
    out = []
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in A], n)]
        for (r, q, j) in trip:
            x = (A[q][0] + 1, A[q][1], 1)
            for k in range(len(A) - 1, len(N) + 1):
                M1 = N[:k] + [x]
                if len(M1) > 44 or not M1 < SRO: continue
                out.append(mstr(M1))
    return out
def work(key):
    M1 = parse(key); cnt = collections.Counter(); ex = {}
    if not std(M1): cnt['not standard'] += 1; return cnt, ex
    cnt['standard'] += 1
    c, e_ = measure(M1)
    if not c: cnt['standard, not qn'] += 1; return cnt, ex
    cnt['standard, qn'] += 1
    if c.get('T2VRAQNDom.Lc.FAIL'): cnt['matrices where T2VRAQNDom fails'] += 1
    if c.get('T2SeedQNDomF.FAIL'): cnt['matrices where T2SeedQNDomF fails'] += 1
    w = weak(M1); cnt['T2VRAQNDomW.%s' % ('ok' if w else 'FAIL')] += 1
    if not w: ex['T2VRAQNDomW FAIL'] = (len(M1), key)
    N2 = [tuple(c) for c in trio.expand([list(c) for c in M1], 2)]
    r = GW.check_w(N2)
    if r is None: cnt['M[2]: eval fail'] += 1; return cnt, ex
    cnt['M[2]'] += 1
    if r[0]: cnt['M[2]: VSmallRAll (present form) violated'] += 1
    if r[1]: cnt['M[2]: VW violated'] += 1; ex['VW'] = (len(M1), key)
    if r[2]: cnt['M[2]: FrameClosed (present form) violated'] += 1
    if r[3]: cnt['M[2]: FW violated'] += 1; ex['FW'] = (len(M1), key)
    return cnt, ex
if __name__ == '__main__':
    NB = int(os.environ.get('NB', '300'))
    lines = [l for l in open(sys.argv[1]).read().split('\n') if l.strip()]
    lines.sort(key=len)
    bases = {}
    for l in lines:
        M = parse(l)
        N2 = [tuple(c) for c in trio.expand([list(c) for c in M], 2)]
        for k in range(len(M) + 1, min(len(N2), 26) + 1):
            A = N2[:k]; key = mstr(A)
            if key in bases: continue
            b = bases_of(A)
            if b: bases[key] = (A, b)
        if len(bases) >= NB: break
    bl = sorted(bases.values(), key=lambda t: len(t[0]))[:NB]
    print('bases:', len(bl), ' lengths', len(bl[0][0]) if bl else None, '..', len(bl[-1][0]) if bl else None, flush=True)
    seen = set(open(sys.argv[1]).read().split('\n'))
    keys = []
    for a in bl:
        for key in cands(a):
            if key not in seen: seen.add(key); keys.append(key)
    print('new candidates:', len(keys), flush=True)
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for c, e in pool.imap_unordered(work, keys, chunksize=20):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
