"""c1-last-dom: structure of `T2VRACDomT` (V3ACpFSeedCDom.lean).  C1 matrices (t = 2, q = P_0(x) != r, q not the last
counted child of r, upg M (x-1) = none).  T = M.take x, V = v_M(r), qnS = V + omega^(1 + bump terms of q before x),
X1 = spArg(v_T(r), 0, sum of o_T over CL_T(r)).
  levT   : every level of r in M (PathLvAll and V) with u <= V is a level of r in T
  high   : every summand of X1 is >= Omega_{V+1}
  argT   : for a level u <= V of r in T: u = v_T(k) for a column k with o_T(k) = psi_u(X1)  (as `path_arg`)
  litT   : every component of qnS at a level u <= V of r in T is literally a component of V or of X1 at u
  levNT  : every level u <= V of r in N = M[n] (n = 2, 3) is a level of r in T
  lit    : a component g of qnS at a level u <= V of r in M is literally a component of X1 at u
  litV   : g is a component of V at u;  le: g <= X1;  om: g <= Omega_qnS
Each component is counted once with the first of: litV, lit, om, le, NONE.
Usage: CAP=600 NP=1 nice -n 15 python3 probe_c1.py SET.pkl ..."""
import sys, json, collections, os, random
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, spa, sumN, succ
from vracopy import frames
import trio, ytosk_eval as Y
from pv2 import load
T = Y.tstr


def summands(t):
    out = []
    while t:
        out.append((t[0], t[1], Z)); t = t[2]
    return out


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
    cnt['matrices'] += 1
    fM, pM = frames(C); fT, pT = frames(CT)
    UM = {u for u in pM[r] | {V} if not lt(V, u)}
    UT = {u for u in pT[r] | {CT.v(r)} if not lt(V, u)}
    Sq = Y.add(V, Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])))
    X1 = spa(CT.v(r), sumN([CT.o(d) for d in CT.CL(r)]))
    cnt['levT.cases'] += 1
    if not UM <= UT: cnt['levT.fail'] += 1; keep(ex, 'levT', M, dict(UM=[T(u) for u in UM], UT=[T(u) for u in UT]))
    cnt['X1 = 0'] += (X1 == Z)
    if not all(not lt(g, (succ(V), Z, Z)) for g in summands(X1)):
        cnt['high.fail'] += 1; keep(ex, 'high', M, dict(X1=T(X1), V=T(V)))
    for u in UT:
        cnt['argT.cases'] += 1
        if not any(CT.v(k) == u and CT.o(k) == (u, X1, Z) for k in range(r + 1)):
            cnt['argT.fail'] += 1; keep(ex, 'argT', M, dict(u=T(u), X1=T(X1)))
    for u in UT:
        cV = comps(u, V); cX = comps(u, X1)
        for g in comps(u, Sq):
            cnt['litT.comps'] += 1
            if not (g in cV or g in cX):
                cnt['litT.fail'] += 1; keep(ex, 'litT', M, dict(u=T(u), g=T(g), Sq=T(Sq), X1=T(X1), V=T(V)))
    for n in (2, 3):
        N = trio.expand(M, n); CN = Ctx(N)
        if not CN.ok: continue
        fN, pN = frames(CN)
        UN = {u for u in pN[r] | {CN.v(r)} if not lt(V, u)}
        cnt['levNT.cases'] += 1
        if not UN <= UT: cnt['levNT.fail'] += 1; keep(ex, 'levNT', M, dict(n=n, UN=[T(u) for u in UN], UT=[T(u) for u in UT]))
        if not UT <= UN: cnt['levTN.fail (T-level not an N-level)'] += 1
    for u in UM:
        cV = comps(u, V); cX = comps(u, X1)
        for g in comps(u, Sq):
            if g in cV: k = 'litV'
            elif g in cX: k = 'lit'
            elif le(g, (Sq, Z, Z)): k = 'om'
            elif le(g, X1): k = 'le'
            else: k = 'NONE'
            cnt['comp ' + k] += 1
            if k in ('le', 'NONE', 'om'): keep(ex, 'comp ' + k, M, dict(u=T(u), g=T(g), Sq=T(Sq), X1=T(X1), V=T(V)))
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
            print(f.split('/')[-1], len(data), flush=True)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str))
