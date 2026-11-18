"""At the pairs C1 where s - V has a summand above V: which part of the trigger fails? (2026-11-18; probe_tail_cond.py
with the counters K: y = 0, B >= y (y != 0), not Omega_a < psi_s(y); and the kind of c: row 2 = 1 (W = omega(..)),
an upgrade (W = last summand of v(k)), or W = 1; whether P_1(c) = i.)
Old docstring: Which condition of the frame removes the summands above V from s - V?
probe_nested_src.py: at the 39,246 frames where NestedKeepLow is read, every summand of s - V has its subscript <= V.
probe_tail_lev.py: at guarded columns of P = M[n - 1] in general, 47,367 values have a summand above V.
Here, at a guarded column i of P (r a row-1 ancestor of i) and a counted child c of i, with a = v_P(i), s = v_P(c),
the conditions are added one at a time:
  C0  V < s;  C1  C0 and V < a;  C2  C1 and the trigger in P (B < y, Omega_a < psi_s(y));
  C3  C1 and the trigger after the shift;  C4  C3 and a nonzero high part (the frames of VDomNested).
For each: the number of (i, c), and how many have a summand above V in s - V, and in a - V.
usage: nice -n 15 python3 probe_tail_cond.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, split, succ
from vracopy import sh, shf
import probe_t2vra_esc as E
import trio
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
    x = len(M) - 1
    if x < 1 or M[x][2] == 0 or not [tuple(c) for c in M] < [tuple(c) for c in SRO]: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None: return cnt, ex
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        V = CP.v(r); V2 = CN.v(r + L)
        for i in range(r, len(P)):
            if not E.le1(CP, r, i): continue
            cl = CP.CL(i); a = CP.v(i); fa = shf(V, V2, a)
            for idx, c in enumerate(cl):
                s, y, _ = CP.o(c)
                if not lt(V, s): continue
                B = CP.pre(i, cl[:idx]); sB = sh(V, V2, B)
                conds = ['C0']
                if lt(V, a):
                    conds.append('C1')
                    if lt(B, y) and lt((a, Z, Z), (s, y, Z)): conds.append('C2')
                    s3, y3, _ = sh(V, V2, CP.o(c))
                    if lt(sB, y3) and lt((fa, Z, Z), (s3, y3, Z)):
                        conds.append('C3')
                        if split(y3, (succ(s3), Z, Z))[0] != Z: conds.append('C4')
                hs = high(Y.sub(s, V), V); ha = high(Y.sub(a, V), V)
                if 'C1' in conds and hs:
                    kind = 'row2=1' if P[c][2] == 1 else ('upgrade' if CP.upg(c) is not None else 'W=1')
                    kind += ', P1(c)=i' if CP.e.par(1, c) == i else ', P1(c)!=i'
                    if y == Z: why = 'y = 0'
                    elif not lt(B, y): why = 'B >= y != 0'
                    elif not lt((a, Z, Z), (s, y, Z)): why = 'not Omega_a < psi_s(y)'
                    else: why = 'trigger holds'
                    cnt['K %s; %s' % (why, kind)] += 1
                    keep(ex, 'K %s; %s' % (why, kind), (len(M), ms(M), n, i, c, 'V=' + T(V), 'a=' + T(a), 's=' + T(s), 'y=' + T(y), 'B=' + T(B)))
                for k in conds:
                    cnt[k + ' pairs'] += 1
                    if hs:
                        cnt[k + ' s - V has a summand above V'] += 1
                        keep(ex, k + ' s', (len(M), ms(M), n, i, c, 'V=' + T(V), 'a=' + T(a), 's=' + T(s)))
                    if ha:
                        cnt[k + ' a - V has a summand above V'] += 1
                        keep(ex, k + ' a', (len(M), ms(M), n, i, c, 'V=' + T(V), 'a=' + T(a), 's=' + T(s)))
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
