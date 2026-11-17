"""Is FrameDomW trivial at the seed frame (r, Lc, q) of N = M[n] in the configuration qn? (2026-11-17)
Case qn: x = the last column, r = P_2(x), q = P_0(x) != r, CL M r = Lc ++ [q]. In N = M[n] (n = 2, 3) the frame of r
at its child q has the state B (before q) and o_N(q) = psi(s', y).  FrameDomW V B s' (H s' y) asks only about
C with B + Omega_{s'} <= C <= H s' y.  It holds with no bound on the components of s' (the first field of
T2SeedQNDom) when
  (a) H s' y = y (every summand of y is >= Omega_{s'+1}),
  (b) y = B + R (B is a prefix of y, in summands), and
  (c) the head subscript t of R has s' as a prefix (in summands):
then C = B + gamma with Omega_{s'} <= gamma <= R (app_between), the head subscript of gamma is between s' and t, so it
has s' as a prefix (app_between again), and every component of s' and of B at u <= V is a component of C.
Counts the seed frames and the failures of (a), (b), (c), split by Lc = [] and Lc != [].
usage: nice -n 15 python3 probe_seed_qn_prefix.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
QN = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f'
for p in [QN, '/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
from cex_inv import H
import trio
from multiprocessing import Pool
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def summ(t):
    out = []
    while t:
        out.append((t[0], t[1], Z)); t = t[2]
    return out
def unsumm(L):
    t = Z
    for a, b, _ in reversed(L): t = (a, b, t)
    return t
def measure(M):
    M = [list(c) for c in M]; cnt = collections.Counter(); ex = None
    x = len(M) - 1
    if x < 1 or M[x][2] == 0 or not [tuple(c) for c in M] < [tuple(c) for c in SRO]: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if not clM or clM[-1] != q: return cnt, ex
    tag = 'Lc = []' if len(clM) == 1 else 'Lc != []'
    for n in (2, 3):
        N = trio.expand(M, n); CN = Ctx(N)
        if not CN.ok: continue
        cl = CN.CL(r)
        if q not in cl: cnt[tag + ': q not a counted child of r in N'] += 1; continue
        idx = cl.index(q)
        B = CN.pre(r, cl[:idx]); s1, y, _ = CN.o(q); V = CN.v(r)
        if not (lt(B, y) and lt((V, Z, Z), (s1, y, Z))):
            cnt[tag + ': the seed frame does not rewrite'] += 1; continue
        cnt[tag + ': seed frames'] += 1
        bad = None
        if H(s1, y) != y: bad = 'a'
        else:
            sB, sy = summ(B), summ(y)
            if sy[:len(sB)] != sB or len(sy) == len(sB): bad = 'b'
            else:
                t = sy[len(sB)][0]
                ss, st = summ(s1), summ(t)
                if st[:len(ss)] != ss: bad = 'c'
        if bad:
            cnt[tag + ': fails (' + bad + ')'] += 1
            if ex is None: ex = (len(M), ms(M), n, bad)
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = []
    for M in batch:
        c, e = measure(M); tot.update(c)
        if e: exs.append(e)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = []
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c); best = sorted(best + e)[:3]
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for b in best: print('EX', b)
