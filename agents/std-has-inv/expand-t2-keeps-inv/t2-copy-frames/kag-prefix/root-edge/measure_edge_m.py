"""measure_edge_m: the residual RootEdgeM of V3ACpVEdgeM.lean, exactly as in Lean, on M alone, and the instances of
the antecedent of KAEdgeOff.

For a t = 2 matrix M below SRO (x last column, r = P_2(x), L = x - r, q = P_0(x)):
RootEdgeM (only if q != r):  V = v_M(r),  V' = qnS M rho r L q = add V (omega (sumN (1 :: bump terms of q in M before x))).
  KAEdge V V' 0: for every summand s of V that is not a summand of V', every g in comps 0 s is <= Omega_{V'},
  or lev (last V') = V.
  Counted: steps with q != r, steps with a lost summand, steps with a lost summand that has a nonzero component,
  failures of RootEdgeM, of the strong form (g <= Omega_{V'} alone) and of the shape (lev (last V') = V) at the
  steps with a lost nonzero component.
  'table': per step, the subscript w of W = last V' against V (w=0, w=V, w<V, w>V), whether a summand of V is lost,
  whether a lost summand has a nonzero component at the level 0, and whether the strong form holds.
The level-u form RootEdgeMU at the levels of the copy frames is KAEdge at the frames: ../../v-dom/measure_res.py.
KAEdgeOff: its antecedent is v_P(r) != v_M(r). For n >= 3 it is false (vr_N). For n = 2, P = M.take x:
  counted: steps with v_take(r) != v_M(r); at those steps KAEdge V V' u is measured at the copy frames of n = 2
  (V = v_take(r), V' = v_{M[2]}(r + L), levels as T2VRAK).

The KAEdgeOff part runs only with OFF=1 (it is proved in Lean, V3ACpVEdgeOff.lean; measure_edge_m_graftM36_v1.log
has it for graftM36: 5,339 steps with v_take(r) != v_M(r), none of them with a copy frame).

usage: CAP=<n> FULLMAX=<m> NPROC=<k> [OFF=1] python3 measure_edge_m.py [SET ...] | --not SET ...
  (big sets under flock tmp/bigset.flock)"""
import os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'v-dom'))
from common import *
def kaedge(V, V2, u):
    """(holds, strong, shape_ok, has_lost, has_nonzero)"""
    sV, sV2 = summ(V), summ(V2); W = last(V2)
    shape = bool(W) and W[0] == V
    ok = strong = True; lost = nz = False
    for s in sV:
        if s in sV2: continue
        lost = True
        for g in comps(u, s):
            if g != Z: nz = True
            if not le(g, (V2, Z, Z)):
                strong = False
                if not shape: ok = False
    return ok, strong, shape, lost, nz
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    cnt['t2 matrices'] += 1
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    VM = C.v(r); q = C.e.par(0, x)
    if q is not None and q != r:
        cnt['RootEdgeM: steps with q != r'] += 1
        X = sumN([ONE] + [C.bumpTerm(q, j) for j in C.ch(q) if j < x])
        V2 = Y.sf(Y.add(VM, Y.omega(X)))
        ok, strong, shape, lost, nz = kaedge(VM, V2, Z)
        W = last(V2); w = W[0]
        cls = 'w=0' if w == Z else ('w=V' if w == VM else ('w<V' if lt(w, VM) else 'w>V'))
        note('table: %s lost=%s nonzero=%s strong=%s' % (cls, lost, nz, strong), ('V', T(VM), 'V2', T(V2)))
        if lost: cnt['RootEdgeM: steps with a lost summand'] += 1
        if nz:
            cnt['RootEdgeM: steps with a lost nonzero component'] += 1
            if not shape: note('RootEdgeM: shape FAILS', ('V', T(VM), 'V2', T(V2)))
        if not strong: note('RootEdgeM: strong form FAILS', ('V', T(VM), 'V2', T(V2)))
        if not ok: note('RootEdgeM FAILS', ('V', T(VM), 'V2', T(V2)))
    if not os.environ.get('OFF'): return cnt, ex
    CT = Ctx(M[:x])
    if CT.ok and CT.v(r) != VM:
        note('KAEdgeOff: steps with v_take(r) != v_M(r)', ('r', r, 'L', L, 'upg_M(r)', C.upg(r)))
        done = set()
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, 2):
            for u in us:
                if u in done: continue
                done.add(u)
                cnt['KAEdgeOff: (step, level)'] += 1
                ok, strong, shape, lost, nz = kaedge(V, V2, u)
                if nz: cnt['KAEdgeOff: (step, level) with a lost nonzero component'] += 1
                if not ok: note('KAEdgeOff FAILS', ('u', T(u), 'V', T(V), 'V2', T(V2)))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    t0 = time.time()
    cap = int(os.environ.get('CAP', '0')); fullmax = int(os.environ.get('FULLMAX', '0'))
    names = sys.argv[1:]
    if names and names[0] == '--not':
        sets = [f for f in SETS if f.split('/')[-1].replace('.pkl', '') not in names[1:]]
    else:
        sets = [f for f in SETS if not names or f.split('/')[-1].replace('.pkl', '') in names]
    tot = collections.Counter(); exs = {}
    with Pool(int(os.environ.get('NPROC', '1'))) as pool:
        for f in sets:
            data = load(f); full = len(data)
            if cap and len(data) > max(cap, fullmax):
                random.seed(11); data = random.sample(list(data), cap)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print(f.split('/')[-1], 'used', len(data), 'of', full, round(time.time() - t0), 's',
                  json.dumps(dict(tot), sort_keys=True), flush=True)
            del data
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
    print('seconds', round(time.time() - t0))
