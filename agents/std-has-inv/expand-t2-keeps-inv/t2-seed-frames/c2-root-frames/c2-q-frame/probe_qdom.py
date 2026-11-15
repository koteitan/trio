"""Case C2, the frame of q at r in N = M[n]: the two halves of FrameDom V X' s' (H s' Y) and a stronger statement
about the components of s' = v_N(q).
  FrameDom a B s X: for u <= a and C in (max(B, Omega_s), X], every g in comps u B or comps u s is <= C, or <= a
  component of C at u, or <= a component of a at u.
  B-half : the components of X'.  It follows from Lhd z X' X_M (T2C2RootRel4) and H(s', Y) < X_M.
  s-half : the components of s'.
  QDom   : for every level u <= V and every g in comps u s':  g <= Omega_{s'}  or  g <= X'  or  g <= a component of
           V at u.   (QDom implies the s-half and, at u = V, QVSF.)
usage: nice -n 15 python3 probe_qdom.py nmax file.json [...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
import probe_c2res as PR
from probe_c2res import A, trio, Y, Z, ONE, lt, le, lhd, lhdE, summ, mstr, spa, sumN, split, succ, H, comps
from lhd_exact import indices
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
        Xp = spa(V, sumN([CN.o(d) for d in clM])); sq, yq, _ = CN.o(q)
        tq = lt(Xp, yq) and lt((V, Z, Z), (sq, yq, Z))
        if tq: note('H(s\', Y) < X_M', lt(H(sq, yq), XM), n)
        note('o_N(r) = psi_V(H(s\', Y)) when the frame rewrites', (not tq) or CN.o(r) == (V, H(sq, yq), Z), n)
        us = set([Z, V]); indices(sq, us); indices(V, us); indices(Xp, us)
        us = [u for u in us if le(u, V)]
        ok = True; okV = True
        for u in us:
            cv = comps(u, V)
            for g in comps(u, sq):
                if le(g, (sq, Z, Z)) or le(g, Xp) or any(le(g, d) for d in cv): continue
                ok = False
        note('QDom (all levels u <= V)', ok, n)
        cnt['number of levels u <= V tested: %d' % min(len(us), 6)] += 1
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
