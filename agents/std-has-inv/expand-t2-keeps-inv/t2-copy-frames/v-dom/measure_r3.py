"""measure_r3: the instances of the residual VDomUR3 (V3ACpVSmall.lean) at the copy frames (n = 2, 3).
(A): q in summands V, not q < eps_0, AbsBase V V' u a* q.
(B): the step has P_0(x) != r, q = last V', not q < eps_0, AbsBase V V' u a* q.
AbsBase: q in summands V', q < h (h = head (sub a* V)), u < lev h, q not in summands (lev h).
(measure_r3_small.log was made with the earlier clause 'not (lev h = V and q in summands V)', which admits more q.)
Counted per (frame, level, q): instances of (A) and (B), those where comps u q has a nonzero element, and
failures of the conclusion (g <= Omega_{f a}, g <= sh B, or g <= a component of f(a)).
Also the instances of VDomUR2 that VDomUR3 drops (q < eps_0), with and without a nonzero component.
usage: CAP=<n> FULLMAX=<m> NPROC=<k> python3 measure_r3.py [SET ...] | --not SET ..."""
from common import *
from measure_res import descend
import time
EPS0 = (Z, (ONE, Z, Z), Z)
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    cnt['t2 matrices'] += 1
    up = C.e.par(0, x) != r
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    for n in (2, 3):
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            ast = descend(V, a); A = Y.sub(ast, V)
            if not A: continue
            h = (A[0], A[1], Z); sV = summ(V); sV2 = summ(V2)
            fa = shf(V, V2, a); sB = sh(V, V2, B); W = last(V2)
            for u in us:
                if not lt(u, h[0]): continue
                cfa = None
                for q in sV2:
                    if not lt(q, h) or q in summ(h[0]): continue
                    cls = 'A' if q in sV else ('B' if (q == W and up) else 'other')
                    small = lt(q, EPS0)
                    cq = comps(u, q); nz = any(g != Z for g in cq)
                    key = '(%s) %s' % (cls, 'dropped (q < eps_0)' if small else 'instance of VDomUR3')
                    cnt[key] += 1
                    if nz: note(key + ', nonzero component', (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'a*', T(ast), 'q', T(q)))
                    if not small:
                        if cfa is None: cfa = comps(u, fa)
                        if not all(le(g, (fa, Z, Z)) or le(g, sB) or any(le(g, d) for d in cfa) for g in cq):
                            note('VDomUR3 FAILS', (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'q', T(q)))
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
