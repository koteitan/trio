"""c1-lev-t (2026-12-11): the frames above r that C1LevT reads.  Case C1 (x the last column, r = P_2(x),
q = P_0(x) != r not the last counted child of r, upg(x - 1) = none), T = M.take x, N = M[2].
X1 = arg o_T(r), Y = arg o_N(r), XM = arg o_M(r), V = v_M(r).
Going up from c = r: k = P_0(c), stop when c is not a counted child of k in T or in N, or when the frame (k, c)
does not rewrite in N.  At each frame reached, B = the state of k before c in T (the earlier counted children are
the same in T and N).  Counts: B < X1, B < Y, B < XM, Y <= XM; v(k) <= V and the rewrite in N.
The chain of rewriting frames in N is the derivation of PathLvAll N r u; along it y_N(c) = Y and, if the frames
rewrite in T too, y_T(c) = X1 (the summands of X1 and Y are >= Omega_{V+1} and v(c) <= V, so H(v(c), .) keeps them).
usage: nice -n 15 python3 probe_chainkey.py SET.(pkl|json) [procs]"""
import sys, pickle, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
import trio
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]


def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)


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
    CN = Ctx(trio.expand(M, 2))
    if not CN.ok: return cnt, ex
    V = C.v(r); X1 = CT.o(r)[1]; Yn = CN.o(r)[1]; XM = C.o(r)[1]
    cnt['C1 matrices'] += 1
    c = r
    while True:
        k = C.e.par(0, c)
        if k is None: break
        cl = CT.CL(k); clN = CN.CL(k)
        if c not in cl or c not in clN: break
        B = CT.pre(k, cl[:cl.index(c)])
        BN = CN.pre(k, clN[:clN.index(c)])
        sN, yN, _ = CN.o(c); aN = CN.v(k)
        rewN = lt(BN, yN) and lt((aN, Z, Z), (sN, yN, Z))
        cnt['frame: B_T == B_N %s, v(k) <= V %s, rewrites in N %s' % (B == BN, not lt(V, CT.v(k)), rewN)] += 1
        if not rewN: break
        key = 'rewriting frame: B < X1 %s, B < Y %s, B < XM %s, Y <= XM %s' % (lt(B, X1), lt(B, Yn), lt(B, XM), le(Yn, XM))
        cnt[key] += 1; keep(ex, key, (len(M), ms(M), k, c))
        c = k
    return cnt, ex


def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items(): keep(exs, kk, v)
    return tot, exs


if __name__ == '__main__':
    f = sys.argv[1]
    data = json.load(open(f)) if f.endswith('.json') else pickle.load(open(f, 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
