"""vra-seed-c: `T2VRASeedC` (V3T2VRASV.lean) frame by frame, and the residual `T2VRASeedCLast` (V3ACpFSeedCLast.lean).
t = 2 matrices below SRO in the case C (q = P_0(x) != r, CL_M(r) does not end with q), n = 2, 3, N = M[n], V = v_M(r).
C1: upg M (x-1) = none.  C2: upg M (x-1) != none.
  shape   : CL_N(r) = CL_M(r) ++ [q], v_N(r) = v_M(r), every level of r in N is a level of r in M
  frames  : the frames of r in N: 'pre' (child before the last child of M), 'c0' (the last child of M), 'last' (q)
  QVRAt   : at every frame and every level u of r in N; 'live' = the premise holds (trigger, hi(y) != 0, u <= v_N(r))
            and comps u s is not empty; for the live frames of q the alternative that bounds each component g:
            1 = g <= Omega_s, 2 = g <= the state before q, 3 = g <= a component of v_N(r) at u
  LastM   : the frame of q at the levels of r in M (instead of N) -- a stronger form than `T2VRASeedCLast`
  sub     : o_N(q) has the subscript qnS = V + omega^(1 + bump terms of q before x) (C1 and C2)
  B0      : the frame of q with a trigger: every g in comps 0 qnS (all components, level 0) is <= the state before q
            ('B0.fail' counts the components that are not); BL: the same at the levels of r in N only
  DomT    : C1 only, without N: for a level u <= V of r in M, every g in comps u qnS is <= Omega_qnS, <= X1 or <= a
            component of V at u, where X1 = spArg(V, 0, sum of o over CL_T(r)) in T = M.take x
Usage: CAP=600 NP=2 nice -n 15 python3 probe_seedc.py SET.pkl ..."""
import sys, json, collections, os, random
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, split, succ, spa, sumN
from vracopy import frames
import probe_t2vra_esc as E
import trio, ytosk_eval as Y
from pv2 import load
T = Y.tstr


def keep(ex, key, M, info):
    if key not in ex or len(M) < len(ex[key]['matrix']): ex[key] = dict(matrix=M, **info)


def live(a, B, cv, u):
    s, y, _ = cv
    return (lt(B, y) and lt((a, Z, Z), (s, y, Z)) and split(y, (succ(s), Z, Z))[0] != Z and not lt(a, u)
            and bool(comps(u, s)))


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
    c2 = C.upg(x - 1) is not None
    tag = 'C2' if c2 else 'C1'
    cnt[tag + ' matrices'] += 1
    fM, pM = frames(C)
    UM = pM[r] | {V}
    Sq = Y.add(V, Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])))
    if not c2:
        CT = Ctx(M[:x])
        if CT.ok:
            X1 = spa(CT.v(r), sumN([CT.o(d) for d in CT.CL(r)]))
            for u in UM:
                if lt(V, u): continue
                cv = comps(u, V)
                for g in comps(u, Sq):
                    cnt['C1 DomT.comps'] += 1
                    if not (le(g, (Sq, Z, Z)) or le(g, X1) or any(le(g, d) for d in cv)):
                        cnt['C1 DomT.fail'] += 1; keep(ex, 'C1 DomT', M, dict(u=T(u), g=T(g), X1=T(X1), Sq=T(Sq)))
    for n in (2, 3):
        N = trio.expand(M, n); CN = Ctx(N)
        if not CN.ok: cnt['eval_failed_N'] += 1; continue
        fN, pN = frames(CN)
        a = CN.v(r); cl = CN.CL(r)
        UN = pN[r] | {a}
        cnt[tag + ' shape.cases'] += 1
        if not (cl == clM + [q] and a == V):
            cnt[tag + ' shape.fail'] += 1; keep(ex, tag + ' shape', M, dict(n=n)); continue
        if not UN <= UM:
            cnt[tag + ' levels.fail'] += 1; keep(ex, tag + ' levels', M, dict(n=n))
        if CN.o(q)[0] != Sq:
            cnt[tag + ' sub.fail'] += 1; keep(ex, tag + ' sub', M, dict(n=n))
        for idx, c in enumerate(cl):
            Bc = CN.pre(r, cl[:idx]); cv = CN.o(c)
            kind = 'last' if c == q else ('c0' if idx == len(cl) - 2 else 'pre')
            for u in UN:
                cnt['%s %s QVRAt.cases' % (tag, kind)] += 1
                lv = live(a, Bc, cv, u)
                cnt['%s %s QVRAt.live' % (tag, kind)] += lv
                if not E.qvrat(a, Bc, cv, u):
                    cnt['%s %s QVRAt.fail' % (tag, kind)] += 1; keep(ex, '%s %s QVRAt' % (tag, kind), M, dict(n=n, c=c, u=T(u)))
                if kind == 'last' and lv:
                    ca = comps(u, a)
                    for g in comps(u, cv[0]):
                        alt = ''.join(str(j + 1) for j, b in enumerate(
                            (le(g, (cv[0], Z, Z)), le(g, Bc), any(le(g, d) for d in ca))) if b) or 'NONE'
                        cnt['%s last comp alt %s' % (tag, alt)] += 1
                        key = '%s last alt %s' % (tag, alt)
                        if alt in ('2', '3', '23', 'NONE'):
                            keep(ex, key, M, dict(n=n, u=T(u), g=T(g), s=T(cv[0]), B=T(Bc), V=T(a)))
            if kind == 'last' and lt(Bc, cv[1]) and lt((a, Z, Z), (cv[0], cv[1], Z)):
                for g in comps(Z, cv[0]):
                    cnt[tag + ' B0.comps'] += 1
                    if not le(g, Bc):
                        cnt[tag + ' B0.fail'] += 1; keep(ex, tag + ' B0', M, dict(n=n, g=T(g), s=T(cv[0]), B=T(Bc), V=T(a)))
                for u in UN:
                    if lt(a, u): continue
                    for g in comps(u, cv[0]):
                        cnt[tag + ' BL.comps'] += 1
                        if not le(g, Bc):
                            cnt[tag + ' BL.fail'] += 1; keep(ex, tag + ' BL', M, dict(n=n, u=T(u), g=T(g), s=T(cv[0]), B=T(Bc), V=T(a)))
            if kind == 'last':
                for u in UM:
                    cnt[tag + ' LastM.cases'] += 1
                    cnt[tag + ' LastM.live'] += live(a, Bc, cv, u)
                    if not E.qvrat(a, Bc, cv, u):
                        cnt[tag + ' LastM.fail'] += 1; keep(ex, tag + ' LastM', M, dict(n=n, u=T(u)))
    return cnt, ex


if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '0'))
    sets = [f for f in json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
            if f.split('/')[-1] in sys.argv[1:]]
    tot = collections.Counter(); exs = {}
    with Pool(int(os.environ.get('NP', '2'))) as pool:
        for f in sets:
            data = [m for m in load(f) if len(m) > 1 and m[-1][2] != 0]
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v['matrix']) < len(exs[k]['matrix']): exs[k] = v
            print(f.split('/')[-1], len(data), flush=True)
    print('FINAL')
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str))
