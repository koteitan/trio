"""Case C2: the cut of the state of r with a condition on the replaced subscript (the Lean residual C2QCutL of
V3AC2QCutL.lean).
  CutL s h t  (inner grammar): t is h with a subterm psi a x c replaced by Omega_s, where s = a or s <| a (exact
              Lhd z, tools/lhd_exact.py); the path enters subscripts freely, arguments and tails only at summands
              with subscript >= s.
  CutLN s h t (state grammar): the same below a top-level summand (the summand itself is not the position).
  C2QCutL: the low part of X_M at Omega_{s'+1} is 0 and CutLN s' X_M X'.
  C2QCutA (V3AC2QCutA.lean): the low part of X_M is 0 and CutAN s' (v_M(q)) X_M X', the cut that replaces a
           subterm psi a0 x c with the subscript a0 = v_M(q) (no condition with Lhd).
Also counted: the replaced subscript is v_M(q); the replaced subterm is exactly Omega_{v_M(q)} (x = 0, c = 0).
usage: nice -n 15 python3 probe_qcutl.py nmax file.json [...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
import probe_c2res as PR
from probe_c2res import A, trio, Y, Z, ONE, lt, le, lhd, lhdE, summ, mstr, spa, sumN, split, succ
def cutsLH(s, t, memo):
    """list of (result, replaced subscript)"""
    if not t: return []
    k = (0, t)
    if k in memo: return memo[k]
    a, x, c = t
    out = [((v, Z, Z), w) for v, w in cutsLH(s, a, memo)]
    if le(s, a):
        if lhdE(s, a): out.append(((s, Z, Z), a))
        out += [((a, v, Z), w) for v, w in cutsLH(s, x, memo)] + [((a, x, v), w) for v, w in cutsLH(s, c, memo)]
    memo[k] = out
    return out
def cutsLN(s, t, memo):
    if not t: return []
    a, x, c = t
    return ([((v, Z, Z), w) for v, w in cutsLH(s, a, memo)] + [((a, v, Z), w) for v, w in cutsLH(s, x, memo)] +
            [((a, x, v), w) for v, w in cutsLN(s, c, memo)])
def cutsAH(s, a0, t, memo):
    """CutA s a0 (V3AC2QCutA.lean): the results; with each result the pair (x == 0, c == 0) of the replaced subterm"""
    if not t: return []
    k = (1, t)
    if k in memo: return memo[k]
    a, x, c = t
    out = [((v, Z, Z), w) for v, w in cutsAH(s, a0, a, memo)]
    if a == a0: out.append(((s, Z, Z), (x == Z, c == Z)))
    if le(s, a):
        out += [((a, v, Z), w) for v, w in cutsAH(s, a0, x, memo)] + [((a, x, v), w) for v, w in cutsAH(s, a0, c, memo)]
    memo[k] = out
    return out
def cutsAN(s, a0, t, memo):
    if not t: return []
    a, x, c = t
    return ([((v, Z, Z), w) for v, w in cutsAH(s, a0, a, memo)] + [((a, v, Z), w) for v, w in cutsAH(s, a0, x, memo)] +
            [((a, x, v), w) for v, w in cutsAN(s, a0, c, memo)])
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s.%s' % (key, ok)] += 1
        if ok is False and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    cnt['C2 matrices'] += 1
    clM = Lc0 + [c0]; V = C.v(r)
    XM = spa(V, sumN([C.o(d) for d in clM]))
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        cnt['pairs (M, n)'] += 1
        Xp = spa(V, sumN([CN.o(d) for d in clM])); sq = CN.v(q)
        hi, lo = split(XM, (succ(sq), Z, Z))
        note('v_N(q) = v_M(q) or v_N(q) <| v_M(q)', lhdE(sq, C.v(q)), n)
        note('X\' != X_M', Xp != XM, n)
        hits = [w for v, w in cutsLN(sq, XM, {}) if v == Xp]
        note('C2QCutL', lo == Z and bool(hits), n)
        hA = [w for v, w in cutsAN(sq, C.v(q), XM, {}) if v == Xp]
        note('C2QCutA', lo == Z and bool(hA), n)
        if hA: cnt['C2QCutA: the replaced subterm is Omega_{v_M(q)} with nothing after it: %s' % (all(w == (True, True) for w in hA))] += 1
        if hits:
            cnt['the replaced subscript is v_M(q): %s' % (C.v(q) in hits)] += 1
            cnt['number of positions that give X\': %d' % min(len(hits), 3)] += 1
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
