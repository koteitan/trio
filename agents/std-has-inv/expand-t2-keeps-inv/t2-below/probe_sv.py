"""t2-below, the seed part, case sv: the closed-form residual SVClosed of V3ABlwSV.lean (2026-11-16).
usage: CAP=20000 nice -n 15 python3 probe_sv.py NPROC SET.pkl ...
For a step of type t = 2 in the case sv (q = r, x-1 upgrades to x), T = M.take x, V = v_M(r), o_M(r) = psi_V(X),
o_T(r) = psi_V(X1), X_k = sh(V, V+1)^k (X1) for k = 1..KMAX (default 4):
  vT     : v_T(r) = V and o_T(r) has the subscript V
  closed : X_k is the argument of o_{M[k+1]}(r)   (k = 1, 2; the closed form seed_r_value_svV3)
  lt, otXk, hiX, hiXk, rer, relR : the fields of SVClosed at k (relR decided exactly as in probe_rel.py)
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
A = B.A
from probe_inv3_prefix import Z, lt, le, isOT, summ, succ
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_fields import case_of, mstr
from probe_rel import relR
from probe_fdsh import sh
KMAX = int(os.environ.get('KMAX', '4'))

def one(raw):
    M = [tuple(c) for c in raw]; cnt = collections.Counter(); ex = {}
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    x = len(M) - 1
    if M[x][2] != 1: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None: return cnt, ex
    if case_of(C, M, x, r, q) != 'sv': return cnt, ex
    def note(k, ok, info=None):
        cnt[k + (' ok' if ok else ' FAIL')] += 1
        if not ok and (k not in ex or len(M) < ex[k][0]): ex[k] = (len(M), mstr(M), str(info)[:300])
    V = C.v(r); V1 = succ(V); th = (V1, Z, Z)
    CT = A.ctx(M[:x])
    if not CT.ok: note('eval T', False); return cnt, ex
    old, oT = C.o(r), CT.o(r)
    ok = CT.v(r) == V and bool(old and oT) and old[0] == V and oT[0] == V and old[2] == Z and oT[2] == Z
    note('vT', ok)
    if not ok: return cnt, ex
    X, Xk = old[1], oT[1]
    note('hiX', all(not lt((t[0], t[1], Z), th) for t in summ(X)))
    for k in range(1, KMAX + 1):
        Xk = sh(V, V1, Xk)
        if k <= 2:
            N = [tuple(c) for c in B.trio.expand([list(c) for c in M], k + 1)]; CN = A.ctx(N)
            note('closed', CN.ok and CN.o(r) == (V, Xk, Z), k)
        note('lt', lt(Xk, X), k)
        note('otXk', isOT(Xk), k)
        note('hiXk', all(not lt((t[0], t[1], Z), th) for t in summ(Xk)), k)
        note('rer', B.rer(X, Xk) and X != Xk, k)
        ok, info = relR(V, Xk, X)
        note('relR', ok, (k, info))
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
        print('# done', f, 'matrices', len(data), 'cum sv steps', tot.get('vT ok', 0),
              'cum FAIL', sum(v for k, v in tot.items() if k.endswith(' FAIL')), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
