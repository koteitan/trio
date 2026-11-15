"""c1-last-dom: what `C1LevT` needs.  C1 matrices, T = M.take x, V = v_M(r), s' = qnS, sigma = sh V s',
X1 = the argument of o_T(r), Y_n = sigma^(n-1) X1 (the argument of o_N(r) in N = M[n]).
For every proper row-0 ancestor k of r in T, with c the child of k on the way to r and B = the state of k before c in T:
  the frame (k, c) is on a rewriting path in T (resp. N) iff B < X1 (resp. B < Y_n), given that the argument is passed on.
  cases: 'B=0', 'fixed' (B != 0 and the subscript of the head of B is <= V, so sigma B = B), 'moving' (subscript > V)
  below : B < X1;  between : X1 <= B < Y_3 (a trigger that N has and T does not);  above : Y_3 <= B
Only the ancestors up to the first one where the path stops in N (n = 3) are counted.
Usage: CAP=1500 NP=1 nice -n 15 python3 probe_sw.py SET.pkl ..."""
import sys, json, collections, os, random
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, spa, sumN
from vracopy import sh
import trio, ytosk_eval as Y
from pv2 import load
T = Y.tstr


def keep(ex, key, M, info):
    if key not in ex or len(M) < len(ex[key]['matrix']): ex[key] = dict(matrix=M, **info)


def measure(matrix):
    M = list(matrix); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r); V = C.v(r)
    if clM and clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    Sq = Y.add(V, Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])))
    X1 = spa(CT.v(r), sumN([CT.o(d) for d in CT.CL(r)]))
    Y3 = sh(V, Sq, sh(V, Sq, X1))
    cnt['matrices'] += 1
    c = r; k = CT.e.par(0, r)
    while k is not None:
        cl = CT.CL(k)
        if c not in cl: break
        B = CT.pre(k, cl[:cl.index(c)])
        kind = 'B=0' if B == Z else ('fixed' if not lt(V, B[0]) else 'moving')
        pos = 'below' if lt(B, X1) else ('between' if lt(B, Y3) else 'above')
        cnt['%s %s' % (kind, pos)] += 1
        if pos == 'between' or kind == 'moving':
            keep(ex, '%s %s' % (kind, pos), M, dict(k=k, c=c, B=T(B), X1=T(X1), Y3=T(Y3), V=T(V)))
        # the path continues in N iff B < Y3 and Omega_{v k} < o(c)
        if not lt(B, Y3): break
        if not lt((CT.v(k), Z, Z), (CT.v(c), Y3, Z)): break
        c = k; k = CT.e.par(0, k)
    return cnt, ex


if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '0'))
    sets = [f for f in json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
            if f.split('/')[-1] in sys.argv[1:]]
    tot = collections.Counter(); exs = {}
    with Pool(int(os.environ.get('NP', '1'))) as pool:
        for f in sets:
            data = [m for m in load(f) if len(m) > 1 and m[-1][2] != 0]
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v['matrix']) < len(exs[k]['matrix']): exs[k] = v
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str)[:1500])
