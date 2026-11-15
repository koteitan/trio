"""fd-inputs: the cases of `FDInLow2` (V3ACpFFDLow.lean).  Frames as ../probe_fd.py (rewriting guarded copy frames of
P = M[n-1] with V < s), levels u < V among the subscripts of V, V', f(a) and 0.
  abs  : components g of the summands q of V' with AbsBase V V' u a* q (a* = the base of the descent from a: replace a by
         the subscript of the head of a - V while that subscript is above V; q < head(a* - V), u < lev(a* - V), not
         (lev(a* - V) = V and q a summand of V)).  abs.fail: g is neither <= Omega_{f a} nor below a component of f(a) at u.
  abs2 : the same without the summands q that are summands of the subscript t of the head of a* - V (their
         components are components of t, a subscript of f(a*)); 'kind': q is a summand of V or not (then it is the
         new summand W of V'), and t = V or t < V.
  vnot : components d of V at u that are not components of V' at u.  vnot.fail: as above.
'nz' counts the components that are not 0.
Usage: CAP=600 NP=2 nice -n 15 python3 probe_low.py SET.pkl ..."""
import sys, json, collections, os, random
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, comps
from vracopy import sh, shf
from lhd_exact import indices
import probe_t2vrak as K
import trio, ytosk_eval as Y
from pv2 import load
T = Y.tstr


def summands(t):
    out = []
    while t:
        out.append((t[0], t[1], Z)); t = t[2]
    return out


def desc(V, a):
    while True:
        A = Y.sub(a, V)
        if A and lt(V, A[0]): a = A[0]
        else: return a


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
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        V = CP.v(r); V2 = CN.v(r + L)
        sV = summands(V); sV2 = summands(V2)
        for i in range(r, len(P)):
            if not K.le1(CP, r, i): continue
            cl = CP.CL(i)
            if not cl: continue
            a = CP.v(i)
            rw = False
            for idx, c in enumerate(cl):
                s, y, tail = CP.o(c)
                if tail != Z or not lt(V, s): continue
                B = CP.pre(i, cl[:idx])
                if lt(B, y) and lt((a, Z, Z), (s, y, Z)): rw = True; break
            if not rw: continue
            cnt['columns'] += 1
            fa = shf(V, V2, a)
            ast = desc(V, a); A = Y.sub(ast, V)
            hd = (A[0], A[1], Z) if A else Z; lv = A[0] if A else Z
            cnt['base a* = a' if ast == a else 'base a* != a'] += 1
            us = {Z}
            for t in (V2, fa, V): indices(t, us)
            info = dict(n=n, i=i, V=T(V), V2=T(V2), a=T(a), fa=T(fa), astar=T(ast))
            for u in us:
                if not lt(u, V): continue
                cfa = comps(u, fa)
                ok = lambda g: le(g, (fa, Z, Z)) or any(le(g, e) for e in cfa)
                for q in sV2:
                    if lt(q, hd) and lt(u, lv) and not (lv == V and q in sV):
                        for g in comps(u, q):
                            cnt['abs.comps'] += 1; cnt['abs.nz'] += (g != Z)
                            if g != Z: keep(ex, 'abs.nz', M, dict(info, u=T(u), q=T(q), g=T(g)))
                            # the summands of V' that are summands of the subscript t of the head of a* - V are harmless
                            if q not in summands(lv):
                                cnt['abs2.comps'] += 1; cnt['abs2.nz'] += (g != Z)
                                kind = ('W' if q not in sV else 'V') + (' t=V' if lv == V else ' t<V')
                                cnt['abs2 kind ' + kind] += 1
                                if g != Z: keep(ex, 'abs2.nz ' + kind, M, dict(info, u=T(u), q=T(q), g=T(g), t=T(lv)))
                            if not ok(g): cnt['abs.fail'] += 1; keep(ex, 'abs.fail', M, dict(info, u=T(u), q=T(q), g=T(g)))
                cv2 = comps(u, V2)
                for d in comps(u, V):
                    if d in cv2: continue
                    cnt['vnot.comps'] += 1; cnt['vnot.nz'] += (d != Z)
                    if d != Z: keep(ex, 'vnot.nz', M, dict(info, u=T(u), d=T(d)))
                    if not ok(d): cnt['vnot.fail'] += 1; keep(ex, 'vnot.fail', M, dict(info, u=T(u), d=T(d)))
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
            print(f.split('/')[-1], json.dumps(dict(sorted(tot.items()))), flush=True)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str))
