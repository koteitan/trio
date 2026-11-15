"""t2-below, the seed part, case sv: the residual SVFs2 of V3ABlwFs2.lean (2026-11-16).
usage: CAP=20000 nice -n 15 python3 probe_svfs2.py NPROC SET.pkl ...
For a step of type t = 2 in the case sv, T = M.take x, V = v_M(r), o_M(r) = psi_V(X), o_T(r) = psi_V(X1):
  base  : X1 = fs X m for a natural m in 0..MMAX (default 40)                      (the least such m is used below)
  shift : sh(V, V+1)(fs X j) = fs X (j+1) for j = m, ..., m+JN-1 (JN default 6)
  side  : ValidLt X j and fs X j != init X for j = m+1, ..., m+JN
  m     : the value of m;   hole : v_M(x-1) = V + omega and fs (V + omega) m = v_T(x-1)
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
A = B.A
import ytosk_eval as Y
from probe_inv3_prefix import Z, ONE, succ, fs, init
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_fields import case_of, mstr
from probe_svfs import natT, validLt
from probe_fdsh import sh
OM = (Z, ONE, Z)
MMAX = int(os.environ.get('MMAX', '40')); JN = int(os.environ.get('JN', '6'))

def one(raw):
    M = [tuple(c) for c in raw]; cnt = collections.Counter(); ex = {}
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    x = len(M) - 1
    if M[x][2] != 1: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or case_of(C, M, x, r, q) != 'sv': return cnt, ex
    def note(k, ok, info=None):
        cnt[k + (' ok' if ok else ' FAIL')] += 1
        if not ok and (k not in ex or len(M) < ex[k][0]): ex[k] = (len(M), mstr(M), str(info)[:300])
    CT = A.ctx(M[:x]); V = C.v(r); V1 = succ(V)
    if not (CT.ok and CT.v(r) == V and C.o(r)[0] == V and CT.o(r)[0] == V): note('form', False); return cnt, ex
    X, X1 = C.o(r)[1], CT.o(r)[1]
    ms = [m for m in range(0, MMAX + 1) if fs(X, natT(m)) == X1]
    note('base', bool(ms))
    if not ms: return cnt, ex
    m = ms[0]; cnt['m = %d' % m] += 1
    for j in range(m, m + JN):
        note('shift', sh(V, V1, fs(X, natT(j))) == fs(X, natT(j + 1)), (m, j))
        note('side', validLt(X, natT(j + 1)) and fs(X, natT(j + 1)) != init(X), (m, j + 1))
    note('hole', C.v(x - 1) == Y.add(V, OM) and fs(Y.add(V, OM), natT(m)) == CT.v(x - 1), m)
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
        print('# done', f, 'matrices', len(data), 'cum sv steps', tot.get('base ok', 0) + tot.get('base FAIL', 0),
              'cum FAIL', sum(v for k, v in tot.items() if k.endswith(' FAIL')), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
