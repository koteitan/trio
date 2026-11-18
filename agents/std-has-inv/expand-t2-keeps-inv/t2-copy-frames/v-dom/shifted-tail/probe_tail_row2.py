"""The tail of a rewriting child at a row-1 ancestor, in standard matrices themselves (2026-11-18).
For every matrix X of FAMILY.pkl (all standard), every column i, every strict row-1 ancestor p of i with
v(p) < v(i), and every counted child c of i (frame CL X i = Lc ++ c :: R, B = spArg(v(i), 0, sum o(Lc)),
o(c) = psi_s(y)) with v(p) < s:
  T0  no further condition;  T1  the frame rewrites (B < y and Omega_{v(i)} < psi_s(y));
  H1  T1 and p = P_2(j) for a column j > c;  H2  T1 and p = P_2(x) for the last column x (x > c).
(probe_tail_std.py with H1, H2.)
Counts the triples and those where s - v(p) has a summand with subscript above v(p) (the negation of
"nestedSubs v(p) n (s - v(p)) = []"); also whether v(i) - v(p) has one.
usage: nice -n 15 python3 probe_tail_row2.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
from multiprocessing import Pool
import ytosk_eval as Y
T = Y.tstr
def high(X, V):
    while X:
        if lt(V, X[0]): return True
        X = X[2]
    return False
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def measure(M):
    M = [list(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not [tuple(c) for c in M] < [tuple(c) for c in SRO]: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for i in range(len(M)):
        a = C.v(i); cl = C.CL(i)
        if not cl: continue
        p = C.e.par(1, i)
        while p is not None:
            V = C.v(p)
            if lt(V, a):
                ha = high(Y.sub(a, V), V)
                for idx, c in enumerate(cl):
                    s, y, _ = C.o(c)
                    if not lt(V, s): continue
                    B = C.pre(i, cl[:idx])
                    ks = ['T0']
                    if lt(B, y) and lt((a, Z, Z), (s, y, Z)):
                        ks.append('T1')
                        if any(C.e.par(2, j) == p for j in range(c + 1, len(M))): ks.append('H1')
                        if len(M) - 1 > c and C.e.par(2, len(M) - 1) == p: ks.append('H2')
                    hs = high(Y.sub(s, V), V)
                    for k in ks:
                        cnt[k + ' triples'] += 1
                        if hs:
                            cnt[k + ' s - v(p) has a summand above v(p)'] += 1
                            keep(ex, k + ' s', (len(M), ms(M), 'i=%d p=%d c=%d' % (i, p, c), 'v(p)=' + T(V), 'a=' + T(a), 's=' + T(s), 'y=' + T(y), 'B=' + T(B)))
                        if ha:
                            cnt[k + ' a - v(p) has a summand above v(p)'] += 1
                            keep(ex, k + ' a', (len(M), ms(M), 'i=%d p=%d c=%d' % (i, p, c), 'v(p)=' + T(V), 'a=' + T(a), 's=' + T(s)))
            p = C.e.par(1, p)
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for k, v in e.items(): keep(exs, k, v)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for k, v in e.items(): keep(best, k, v)
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, v)
