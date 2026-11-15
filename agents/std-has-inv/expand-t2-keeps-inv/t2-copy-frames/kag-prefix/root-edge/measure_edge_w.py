"""measure_edge_w (version 2): the residual RootEdgeWB of V3ACpVSmall.lean, exactly as in Lean, at the levels of the
copy frames.
Per t = 2 step with q = P_0(x) != r and per level u of a copy frame of P = M[n-1] (n = 2, 3; u <= V; once per (n, u)):
  V = v_M(r), V' = qnS = add V (omega (sumN (1 :: bump terms of q in M before x))), W = last V' = psi_w(Y).
  antecedent: w != 0, w != V, u < w.
  conclusion (KAEdgeB V V' u): for every summand s of V that is not in V' and not below eps_0, every g in comps u s is
              <= Omega_{V'}, or (s < W and g <= some d in comps u V').   (lev W = V is excluded by the antecedent)
Counted: (step, level) pairs with q != r; with the antecedent; with the antecedent and a lost summand;
with the antecedent and a lost summand >= eps_0; with a nonzero component of such a summand at u; failures.
Also the (step, level) pairs by the class of w and the position of u, and the pairs with u = w, w not in {0, V}
(the case proved by kAEdge_add_same) that lose a summand.
Version 1 (measure_edge_w_small_v1.log): the antecedent with u <= w and all lost summands (RootEdgeW before
kAEdge_add_same and comps_small); its 18 pairs with a lost summand all have 0 < u.

usage: CAP=<n> FULLMAX=<m> NPROC=<k> python3 measure_edge_w.py [SET ...] | --not SET ..."""
import os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'v-dom'))
from common import *
EPS0 = (Z, (ONE, Z, Z), Z)
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    VM = C.v(r); q = C.e.par(0, x)
    if q is None or q == r: return cnt, ex
    cnt['t2 steps with q != r'] += 1
    X = sumN([ONE] + [C.bumpTerm(q, j) for j in C.ch(q) if j < x])
    V2 = Y.sf(Y.add(VM, Y.omega(X))); W = last(V2); w = W[0]
    sV, sV2 = summ(VM), summ(V2)
    lost = [s for s in sV if s not in sV2]
    cls = 'w=0' if w == Z else ('w=V' if w == VM else ('w<V' if lt(w, VM) else 'w>V'))
    for n in (2, 3):
        done = set()
        for CN, CP, V, V2n, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            if not done:
                if V != VM: note('BAD: v_P(r) != v_M(r) at a copy frame')
                if V2n != V2: note('BAD: v_N(r+L) != qnS')
            for u in us:
                if u in done: continue
                done.add(u)
                cnt['(step, level)'] += 1
                pos = 'u=0' if u == Z else ('u=w' if u == w else ('0<u<w' if lt(u, w) else 'w<u'))
                cnt['(step, level) %s %s' % (cls, pos)] += 1
                if w == Z or w == VM or lt(w, u): continue
                if u == w:
                    if lost: cnt['u = w (proved case), a summand lost'] += 1
                    continue
                cnt['antecedent'] += 1
                if not lost: continue
                cnt['antecedent, a summand lost'] += 1
                big = [s for s in lost if not lt(s, EPS0)]
                if not big: continue
                cnt['antecedent, a lost summand >= eps_0'] += 1
                cV2 = comps(u, V2)
                nz = False; ok = True
                for s in big:
                    for g in comps(u, s):
                        if g != Z: nz = True
                        if not (le(g, (V2, Z, Z)) or (lt(s, W) and any(le(g, d) for d in cV2))): ok = False
                if nz: note('antecedent, a lost summand >= eps_0 with a nonzero component', (n, 'u', T(u), 'V', T(VM), 'V2', T(V2)))
                if not ok: note('RootEdgeWB FAILS', (n, 'u', T(u), 'V', T(VM), 'V2', T(V2)))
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
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print(f.split('/')[-1], 'used', len(data), 'of', full, round(time.time() - t0), 's',
                  json.dumps(dict(tot), sort_keys=True), flush=True)
            del data
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
    print('seconds', round(time.time() - t0))
