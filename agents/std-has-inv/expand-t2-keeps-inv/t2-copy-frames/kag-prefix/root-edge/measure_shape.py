"""measure_shape: a shape statement on M alone for the root edge (upgrade steps, q = P_0(x) != r).
V = v_M(r), V' = qnS = add V W, W = psi_w(Y) = omega (sumN (1 :: bump terms of q in M before x)).
For w != 0:   every summand s of V that is lost in V' (s not in summands V') is below eps_0 or is a summand of w.
Counted: steps with w != 0; steps with a lost summand; lost summands by kind (below eps_0 / summand of w / OTHER);
for OTHER: the class of w (w = V cannot give OTHER), and whether all components of s at the level 0 are <= Omega_{V'}.
usage: CAP=<n> FULLMAX=<m> NPROC=<k> python3 measure_shape.py [SET ...] | --not SET ..."""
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
    if w == Z: return cnt, ex
    cnt['steps with w != 0'] += 1
    sV, sV2, sw = summ(VM), summ(V2), summ(w)
    lost = [s for s in sV if s not in sV2]
    if not lost: return cnt, ex
    cnt['steps with w != 0 and a lost summand'] += 1
    cls = 'w=V' if w == VM else ('w<V' if lt(w, VM) else 'w>V')
    for s in lost:
        if lt(s, EPS0): cnt['lost summand: below eps_0'] += 1
        elif s in sw: cnt['lost summand: summand of w (%s)' % cls] += 1
        else:
            om = all(le(g, (V2, Z, Z)) for g in comps(Z, s))
            note('lost summand: OTHER (%s) all comps at 0 <= Om_V2: %s' % (cls, om), ('V', T(VM), 'W', T(W), 's', T(s)))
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
