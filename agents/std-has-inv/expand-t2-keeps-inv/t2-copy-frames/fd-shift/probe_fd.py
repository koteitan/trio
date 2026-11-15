"""fd-shift: the inputs of the term lemma `frameDom_sh_root` (V3FDCopyRoot.lean), field by field, at the frames of
`T2CopyK FDshAt` (V3T2VSFC.lean).  t = 2 matrices below SRO, n = 2, 3, N = M[n], P = M[n-1], V = v_P(r), V' = v_N(r+L),
f = shf V V', sigma = sh V V'.  Frame: i >= r, le1 P r i, counted child c of i, o_P(c) = psi_s(y), V < s, B < y,
Omega_a < psi_s(y) (a = v_P(i), B = the state before c).

Fields (u ranges over the subscripts of the terms of the frame, f(a), V, 0; u <= f(a)):
  VDF   : every d in comps u V' is <= Omega_{f a} or <= a component of f(a) at u            (VDomF, all levels)
  VDFB  : ... or <= sigma B                                                                 (VDomU, all levels)
  VDFS  : ... or <= sigma B or <= Omega_{f s}                                               (weakest form used)
  RT    : u <= V: every d in comps u V is <= Omega_{f a} or <= a component of f(a) at u     (RootDom)
  RTB   : ... or <= sigma B
  KG    : a = V: every d in compsAN V V (s - V) is <= Omega_s or <= B
  FOT   : psi_a(B) is in standard form
  EDGE  : once for (M, n) with at least one frame: every d in comps u V (every u) is <= Omega_{V'} or <= a component
          of V' at u                                                                        (VAnc on the edge r -> r+L)
  SSA   : every g in comps u (f s) is 0, <= sigma B, <= Omega_{f s} or <= a component of f(a) at u
          (the hypothesis `hs` of frameDom_of_kind for the frame of N, all levels u <= f(a))
Each failure of VDF.. is split by: u <= V or not, u a level of i in P (LevAt) or not.
Usage: CAP=6000 nice -n 15 python3 probe_fd.py SET.pkl ...   (4 workers)"""
import sys, json, collections, os, random
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, comps, split, succ, isOT
from vracopy import sh, shf, frames
from lhd_exact import indices
import probe_t2vrak as K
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
    r = C.e.par(2, x)
    if r is None: return cnt, ex
    cnt['t2'] += 1
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): cnt['eval_failed'] += 1; continue
        fP, pP = frames(CP)
        V = CP.v(r); V2 = CN.v(r + L)
        edge_done = False
        for i in range(r, len(P)):
            if not K.le1(CP, r, i): continue
            cl = CP.CL(i)
            if not cl: continue
            a = CP.v(i); fa = shf(V, V2, a)
            UP = pP[i] | {a}
            for idx, c in enumerate(cl):
                s, y, tail = CP.o(c)
                if tail != Z or not lt(V, s): continue
                B = CP.pre(i, cl[:idx])
                if not (lt(B, y) and lt((a, Z, Z), (s, y, Z))): continue
                cnt['frames'] += 1
                if not edge_done:
                    edge_done = True; cnt['EDGE.cases'] += 1
                    ue = {Z, V, V2}; indices(V, ue); indices(V2, ue)
                    for u in ue:
                        cv2 = comps(u, V2)
                        for d in comps(u, V):
                            if not (le(d, (V2, Z, Z)) or any(le(d, e) for e in cv2)):
                                cnt['EDGE.fail'] += 1; keep(ex, 'EDGE', M, dict(n=n, V=T(V), V2=T(V2), u=T(u), d=T(d)))
                cnt['frames a=V'] += (a == V)
                fs = shf(V, V2, s); sB = sh(V, V2, B)
                us = {Z, V, fa}
                for t in (V2, fa, sB, fs, V): indices(t, us)
                info = dict(n=n, i=i, c=c, V=T(V), V2=T(V2), a=T(a), s=T(s), B=T(B))
                for u in us:
                    if lt(fa, u): continue
                    cfa = comps(u, fa)
                    low = le(u, V); lev = u in UP
                    tag = ('u<=V' if low else 'u>V') + (',lev' if lev else ',nolev')
                    for d in comps(u, V2):
                        cnt['VD.comps'] += 1
                        if le(d, (fa, Z, Z)) or any(le(d, e) for e in cfa): continue
                        cnt['VDF.fail ' + tag] += 1; keep(ex, 'VDF ' + tag, M, dict(info, u=T(u), d=T(d)))
                        if le(d, sB): continue
                        cnt['VDFB.fail ' + tag] += 1; keep(ex, 'VDFB ' + tag, M, dict(info, u=T(u), d=T(d)))
                        if le(d, (fs, Z, Z)): continue
                        cnt['VDFS.fail ' + tag] += 1; keep(ex, 'VDFS ' + tag, M, dict(info, u=T(u), d=T(d)))
                    for g in comps(u, fs):
                        cnt['SSA.comps'] += 1
                        if not (g == Z or le(g, sB) or le(g, (fs, Z, Z)) or any(le(g, e) for e in cfa)):
                            cnt['SSA.fail ' + tag] += 1; keep(ex, 'SSA ' + tag, M, dict(info, u=T(u), g=T(g)))
                    if low:
                        for d in comps(u, V):
                            cnt['RT.comps'] += 1
                            if le(d, (fa, Z, Z)) or any(le(d, e) for e in cfa): continue
                            cnt['RT.fail ' + tag] += 1; keep(ex, 'RT ' + tag, M, dict(info, u=T(u), d=T(d)))
                            if le(d, sB): continue
                            cnt['RTB.fail ' + tag] += 1; keep(ex, 'RTB ' + tag, M, dict(info, u=T(u), d=T(d)))
                if a == V:
                    for d in K.compsA(V, V, Y.sub(s, V)):
                        cnt['KG.comps'] += 1
                        if not (le(d, (s, Z, Z)) or le(d, B)):
                            cnt['KG.fail'] += 1; keep(ex, 'KG', M, dict(info, d=T(d)))
                if not isOT((a, B, Z)):
                    cnt['FOT.fail'] += 1; keep(ex, 'FOT', M, info)
    return cnt, ex


if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '0'))
    sets = [f for f in json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
            if f.split('/')[-1] in sys.argv[1:]]
    tot = collections.Counter(); exs = {}
    with Pool(int(os.environ.get('NP', '4'))) as pool:
        for f in sets:
            data = load(f)
            data = [m for m in data if len(m) > 1 and m[-1][2] != 0]
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v['matrix']) < len(exs[k]['matrix']): exs[k] = v
            print(f.split('/')[-1], json.dumps(dict(sorted(tot.items()))), flush=True)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str))
