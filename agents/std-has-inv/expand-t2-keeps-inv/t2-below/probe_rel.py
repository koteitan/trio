"""t2-below, the seed part: the residual SeedRel of V3ABlwRel.lean, field by field (2026-11-15).
usage: CAP=6000 nice -n 15 python3 probe_rel.py NPROC SET.pkl ...
For N = M[n] (n = 2, 3; other values with the environment variable NS, e.g. NS=4,5), V = v_M(r):
  form : o_M(r) = psi_V(X), o_N(r) = psi_V(X')
  lt   : X' < X
  hiX, hiX' : every summand of X (of X') is >= Omega_{V+1}
  rer  : REr X X'  (X = P + psi, X' = P + T', T' != 0)
  otX' : X' is in standard form
  relR : RelR V X' X, decided exactly: for every level u <= V and every g in comps u X':
         g < X', or g <= d for some d in comps u V, or every c in (X', X] has a component >= g at the level u
         (levels: V and the subscripts of X' that are <= V; tools/lhd_exact.ex_K decides the last alternative)
  relR.how : which alternative was needed (self = all g < X'; cover = some g needed comps of c or of V)
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
A = B.A
from probe_inv3_prefix import Z, lt, le, isOT, summ, succ
from lhd_exact import comps, indices, ex_K
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_fields import case_of, mstr

NS = tuple(int(k) for k in os.environ.get('NS', '2,3').split(','))   # the numbers n of copies that are measured

def relR(V, Xp, X):
    us = set(); indices(Xp, us)
    us = {u for u in us if le(u, V)} | {V}
    I = (succ(Xp), (X, True)); how = 'self'
    for u in us:
        cv = comps(u, V)
        for g in comps(u, Xp):
            if lt(g, Xp): continue
            how = 'cover'
            if any(le(g, d) for d in cv): continue
            if not ex_K(u, g)(I): continue
            return False, (u, g)
    return True, how

def one(raw):
    M = [tuple(c) for c in raw]; cnt = collections.Counter(); ex = {}
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    x = len(M) - 1
    if M[x][2] != 1: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None: return cnt, ex
    cs = case_of(C, M, x, r, q)
    def note(k, ok, info=None):
        key = '%s %s' % (cs, k)
        cnt[key + (' ok' if ok else ' FAIL')] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), str(info)[:300])
    V = C.v(r); th = (succ(V), Z, Z)
    for n in NS:
        N = [tuple(c) for c in B.trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        old, new = C.o(r), CN.o(r)
        ok = bool(old and new) and old[0] == new[0] == V and old[2] == new[2] == Z
        note('form', ok, n)
        if not ok: continue
        X, Xp = old[1], new[1]
        note('lt', lt(Xp, X), n)
        note('hiX', all(not lt((t[0], t[1], Z), th) for t in summ(X)), n)
        note('hiX\'', all(not lt((t[0], t[1], Z), th) for t in summ(Xp)), n)
        note('rer', B.rer(X, Xp) and X != Xp, n)
        note('otX\'', isOT(Xp), n)
        ok, info = relR(V, Xp, X)
        note('relR', ok, (n, info))
        if ok: cnt['%s relR.how=%s' % (cs, info)] += 1
    return cnt, ex

def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        try: c, e = one(M)
        except Exception as err:
            c = collections.Counter({'EXCEPTION': 1}); e = {'EXCEPTION': (len(M), mstr(M), repr(err)[:300])}
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    nproc = int(sys.argv[1]); assert 1 <= nproc <= 2
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[2:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    for f in sets:
        data = A.load(f)
        if CAP and len(data) > CAP:
            random.seed(11); data = random.sample(list(data), CAP)
        with Pool(nproc, maxtasksperchild=200) as pool:
            for c, e in pool.imap_unordered(work, [data[j:j + 25] for j in range(0, len(data), 25)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
        print('# done', f, 'matrices', len(data), 'cum instances', sum(v for k, v in tot.items() if k.endswith(' form ok')),
              'cum FAIL', sum(v for k, v in tot.items() if k.endswith(' FAIL')), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
