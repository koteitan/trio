"""c1-lev-t (2026-12-11), C1LevTM: at the chain frames above r that rewrite in M, compare the first-difference paths
b = path(B, X_M) and p = path(X_1, X_M) (terms as (s, y, tail), lexicographic).  Classes:
 'b diverges earlier' (b and p split, b takes the earlier component), 'b prefix of p', 'equal paths',
 'p prefix of b' / 'b diverges later' (these would give B >= X_1).
usage: nice -n 15 python3 diffpath_probe.py SET.pkl [procs]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, summ, succ
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
ORD = {'s': 0, 'y': 1, 't': 2}
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def dpath(a, b):
    out = []
    while True:
        if a == b: return None
        if not a or not b: return out
        for i, nm in enumerate('syt'):
            if a[i] != b[i]:
                out.append(nm); a, b = a[i], b[i]; break
def sub(a, path):
    for nm in path:
        if not a: return a
        a = a['syt'.index(nm)]
    return a
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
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
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    XM = C.o(r)[1]; X1 = CT.o(r)[1]; V = C.v(r)
    p = dpath(X1, XM)
    cnt['C1 matrices, X1 == XM %s' % (p is None)] += 1
    if p is not None: cnt['len p = %d' % len(p)] += 1
    if p is not None: cnt['p ends with %s' % (p[-1] if p else '(empty)')] += 1
    if p: cnt['X1 has Z at the end of p %s, XM nonzero there %s' % (sub(X1, p) == Z or not sub(X1, p), bool(sub(XM, p)))] += 1
    c = r; depth = 0
    while True:
        k = C.e.par(0, c)
        if k is None: break
        cl = CT.CL(k); clm = C.CL(k)
        if c not in cl or c not in clm: break
        B = CT.pre(k, cl[:cl.index(c)])
        sM, yM, _ = C.o(c)
        rM = lt(B, yM) and lt((C.v(k), Z, Z), (sM, yM, Z))
        if not rM: break
        if p is not None and lt(B, XM):
            b = dpath(B, XM)
            j = 0
            while j < min(len(b), len(p)) and b[j] == p[j]: j += 1
            if j < len(b) and j < len(p): cls = 'b diverges %s' % ('earlier' if ORD[b[j]] < ORD[p[j]] else 'later')
            elif j == len(b) and j < len(p): cls = 'b prefix of p'
            elif j == len(p) and j < len(b): cls = 'p prefix of b'
            else: cls = 'equal paths'
            big = not lt(B, (succ(V), Z, Z))
            key = '%s: %s, B >= Om_{V+1} %s, B < X1 %s' % ('at r' if depth == 0 else 'above r', cls, big, lt(B, X1))
            cnt[key] += 1; keep(ex, key, (len(M), ms(M), k, c, ''.join(b), ''.join(p)))
            if j < len(b) and j < len(p): cnt['diverge at depth j=%d (len p %d)' % (j, len(p))] += 1
        elif p is not None: cnt['rewrites with B >= XM??'] += 1
        c = k; depth += 1
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items(): keep(exs, kk, v)
    return tot, exs
if __name__ == '__main__':
    f = sys.argv[1]; data = pickle.load(open(f, 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('set', f, 'matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
