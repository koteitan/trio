"""Case C2, the frame of q at r in N = M[n]: the explicit form of the child and of the state of r.
For every C2 matrix and n = 2 .. nmax (X_1 = the state of r in T = M.take x, sigma = sh V s', s' = v_N(q)):
  s' is the same for all n;  CL_N(q) = [x'] and v_N(x') = s';
  arg of o_N(x') = sigma(X_{n-1})   (X_{n-1} = the state of r in M[n-1]);
  Y_n := arg of o_N(q) = step(s', 0, s', sigma(X_{n-1}));  the low part of Y_n at Omega_{s'+1} is 0;
  X_n = H(s', Y_n) = Y_n   (the frame of q rewrites and the state of r in N is Y_n), so X_n = sigma^{n-1}(X_1);
  the state X' before q:  X' < Y_n;  X' vs sigma(X_1);  X' independent of n.
usage: nice -n 15 python3 probe_qframe.py nmax file.json [file.json ...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
import probe_c2res as PR
from probe_c2res import A, trio, Y, Z, ONE, lt, le, lhd, lhdE, summ, mstr, spa, sumN, split, succ, H
from probe_fdsh import sh, shf
def step(a, b, s, y):
    if lt(b, y) and lt((a, Z, Z), (s, y, Z)): return H(s, y)
    return Y.add(b, (s, y, Z))
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s.%s' % (key, ok)] += 1
        if ok is False and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    x = len(M) - 1; clM = Lc0 + [c0]; V = C.v(r)
    T = A.ctx(M[:x])
    if not T.ok: cnt['unresolved T'] += 1; return cnt, ex
    cnt['C2 matrices'] += 1
    note('v_T(r) = v_M(r)', T.v(r) == V)
    X1 = spa(T.v(r), sumN([T.o(d) for d in T.CL(r)]))
    Xprev = X1; s0 = None; Xp0 = None
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: cnt['unresolved N'] += 1; break
        cnt['pairs (M, n)'] += 1
        s1 = CN.v(q)
        if s0 is not None: note("s' independent of n", s1 == s0, n)
        s0 = s1
        note("CL_N(q) = [x'] and v_N(x') = s'", CN.CL(q) == [x] and CN.v(x) == s1, n)
        yx = CN.o(x)[1]
        note("arg of o_N(x') = sigma(X_{n-1})", yx == sh(V, s1, Xprev), n)
        sq, yq, _ = CN.o(q)
        note("Y_n = step(s', 0, s', sigma(X_{n-1}))", yq == step(s1, Z, s1, sh(V, s1, Xprev)), n)
        note("Y_n = sigma(X_{n-1})", yq == sh(V, s1, Xprev), n)
        hi, lo = split(yq, (succ(sq), Z, Z))
        note('low part of Y_n is 0', lo == Z, n)
        Xp = spa(V, sumN([CN.o(d) for d in clM]))
        if Xp0 is not None: note("X' independent of n", Xp == Xp0, n)
        Xp0 = Xp
        note("X' < Y_n", lt(Xp, yq), n)
        XN = spa(V, sumN([CN.o(d) for d in CN.CL(r)]))
        note('X_n = H(s\', Y_n)', XN == H(sq, yq), n)
        note('X_n = Y_n', XN == yq, n)
        if n == 2:
            sX1 = sh(V, s1, X1)
            cnt["X' vs sigma(X_1): %s" % ('eq' if Xp == sX1 else ('lhd' if lhd(Xp, sX1) else ('lt' if lt(Xp, sX1) else 'not lt')))] += 1
            cnt["X' vs X_1: %s" % ('eq' if Xp == X1 else ('lt' if lt(Xp, X1) else 'gt'))] += 1
            XMs = spa(V, sumN([C.o(d) for d in clM]))
            cnt["X_M vs sigma(X_1): %s" % ('eq' if XMs == sX1 else ('lt' if lt(XMs, sX1) else 'gt'))] += 1
        Xprev = XN
    return cnt, ex
def work(args):
    batch, nmax = args
    tot = collections.Counter(); exs = {}
    for M in batch:
        try: c, e = measure(M, nmax)
        except Exception as err:
            c = collections.Counter({'exception': 1}); e = {'exception': (len(M), mstr(M), repr(err))}
        tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    return tot, exs
if __name__ == '__main__':
    from multiprocessing import Pool
    nmax = int(sys.argv[1]); mats = []; seen = set()
    for f in sys.argv[2:]:
        for m in json.load(open(f)):
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            k = tuple(map(tuple, m))
            if k not in seen: seen.add(k); mats.append(k)
    batches = [(mats[i:i + 10], nmax) for i in range(0, len(mats), 10)]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for c, e in pool.imap_unordered(work, batches):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('files', [f.split('/')[-1] for f in sys.argv[2:]], 'distinct matrices', len(mats), 'nmax', nmax)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
