"""measure_res (version 2): the two residuals of agent CpV, exactly as in Lean, in one pass over the copy frames of
T2VRAK (P = M[n-1], N = M[n], n = 2, 3; r <= i, le1 P r i; CL P i = Lc ++ c :: R; u in LevAt P i, u <= V).

VDomUR (V3ACpVVDom.lean): a* = desc V (size a) a, A = sub a* V, h = head A, s = lev A.
  AbsBase: q in summands V', q < h, u < s, not (s = V and q in summands V).
  VDomUR: for q with AbsBase, every g in comps u q is <= Omega_{f a}, <= sh B, or <= some d in comps u (f a).
  'VDomUR strong': the same with f(a*) in place of f(a) (the form of the first version of the Lean file; it implies VDomUR).
KAEdge (V3ACpVKA.lean): for a summand q of V that is not a summand of V', every g in comps u q is <= Omega_{V'},
  or (q < last V' and lev (last V') = V).   (it depends on (V, V', u) only: counted once per (n, u).)
  'KAEdge strong': g <= Omega_{V'} alone (the form of the first version; it implies KAEdge).
  'KAEdge shape': a lost summand with a nonzero component has q < last V' and lev (last V') = V.
For reference: the targets VDomU and the first field of KAG2P (outside the prefix case), and the root shape
  V = v_M(r), V' = add V (last V').
The log measure_res_small.log was made with version 1, whose 'VDomUR FAILS' and 'KAEdge FAILS' are the strong forms.

usage: CAP=<n> FULLMAX=<m> NPROC=<k> python3 measure_res.py [SET ...] | --not SET ...
  a set with more than max(CAP, FULLMAX) matrices is cut to a random sample of CAP matrices (seed 11).
  Big sets (std_b, expPt2, ext2n2, ext2, t2ext, graftA3, graftQ3): run under flock tmp/bigset.flock."""
from common import *
import time
def descend(V, a):
    while True:
        A = Y.sub(a, V)
        if A and lt(V, A[0]): a = A[0]
        else: return a
def is_prefix(V, V2):
    sV, sV2 = summ(V), summ(V2)
    return sV2[:len(sV)] == sV
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    cnt['t2 matrices'] += 1
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    for n in (2, 3):
        done = set(); first = True
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            sV = summ(V); sV2 = summ(V2)
            if first:
                first = False
                cnt['roots'] += 1
                if V != C.v(r): note('root: V != v_M(r)', (n,))
                if V2 != Y.add(V, last(V2)): note('root: V2 != add V (last V2)', (n,))
                if not lt(V, V2): note('root: not V < V2', (n,))
            sB = sh(V, V2, B)
            fa0 = shf(V, V2, a)
            ast = descend(V, a); A = Y.sub(ast, V); fa = shf(V, V2, ast)
            pre = is_prefix(V, V2)
            for u in us:
                cnt['frame*level'] += 1
                # KAEdge, once per (n, u)
                if u not in done:
                    done.add(u)
                    cnt['KAEdge: (n,u)'] += 1
                    W = last(V2)
                    for q in sV:
                        if q in sV2: continue
                        cnt['KAEdge: lost summand'] += 1
                        cq = comps(u, q)
                        shape = lt(q, W) and W[0] == V
                        if any(g != Z for g in cq):
                            cnt['KAEdge: lost summand with a nonzero component'] += 1
                            if not shape: note('KAEdge shape FAILS', (n, 'u', T(u), 'V', T(V), 'V2', T(V2), 'q', T(q)))
                        if not all(le(g, (V2, Z, Z)) for g in cq):
                            note('KAEdge strong FAILS', (n, 'u', T(u), 'V', T(V), 'V2', T(V2), 'q', T(q)))
                            if not shape: note('KAEdge FAILS', (n, 'u', T(u), 'V', T(V), 'V2', T(V2), 'q', T(q)))
                # the targets
                c0 = comps(u, fa0)
                if not all(le(g, (fa0, Z, Z)) or le(g, sB) or any(le(g, d) for d in c0) for g in comps(u, V2)):
                    note('target VDomU FAILS', (n, i, cc, T(u)))
                if not pre and not all(le(d, (fa0, Z, Z)) or any(le(d, d2) for d2 in c0) for d in comps(u, a)):
                    note('target KA FAILS', (n, i, cc, T(u)))
                # VDomUR
                if not A: continue
                h = (A[0], A[1], Z)
                if not lt(u, h[0]): continue
                cfa = None
                for q in sV2:
                    if not lt(q, h): continue
                    if h[0] == V and q in sV: continue
                    cnt['VDomUR: antecedent'] += 1
                    cq = comps(u, q)
                    if any(g != Z for g in cq):
                        note('VDomUR: antecedent with a nonzero component',
                             (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'a*', T(ast), 'q', T(q)))
                    if cfa is None: cfa = comps(u, fa)
                    if not all(le(g, (fa, Z, Z)) or le(g, sB) or any(le(g, d) for d in cfa) for g in cq):
                        note('VDomUR strong FAILS', (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'a*', T(ast), 'q', T(q)))
                    if not all(le(g, (fa0, Z, Z)) or le(g, sB) or any(le(g, d) for d in c0) for g in cq):
                        note('VDomUR FAILS', (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'a*', T(ast), 'q', T(q)))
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
    with Pool(int(os.environ.get('NPROC', '2'))) as pool:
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
