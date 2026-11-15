"""t2-below, the seed part: the shape of the arguments X (of o_M(r)) and X' (of o_N(r)) (2026-11-15).
usage: CAP=6000 nice -n 15 python3 probe_seed.py NPROC SET.pkl ...
By case and n (N = M[n], n = 2, 3), V = v_M(r):
  path  : r is the last counted child of k = P_0(r) and the frame (k, r) triggers in M (then PathLvA M rho r is not empty;
          otherwise it is empty and RClaimU at r holds vacuously); 'root' if r has no parent
  hi    : (every summand of X is >= Omega_{V+1}, the same for X')
  tail  : REr writes X = P + t, X' = P + T'; number of summands of T', and the subscript of its first summand
          compared with the subscript of t (lt / eq / gt)
  arg   : X' = X / X' lhd X / X' < X / other;   cert : the certificate of RClaimU
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
A = B.A
from probe_inv3_prefix import Z, lt, le, spa, sumN, summ, succ
from lhd_exact import lhd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_fields import case_of, mstr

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
    def tally(k, info=None):
        key = '%s %s' % (cs, k); cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), str(info)[:200])
    k = C.e.par(0, r)
    if k is None: path = 'root'
    else:
        cl = C.CL(k)
        if not cl or cl[-1] != r: path = 'not last counted'
        else:
            pre = spa(C.v(k), sumN([C.o(d) for d in cl[:-1]])); s, y, _ = C.o(r)
            path = 'trigger' if (lt(pre, y) and lt((C.v(k), Z, Z), (s, y, Z))) else 'no trigger'
    tally('path=%s' % path)
    V = C.v(r); th = (succ(V), Z, Z)
    for n in (2, 3):
        N = [tuple(c) for c in B.trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        old, new = C.o(r), CN.o(r)
        if not (old and new and old[0] == new[0] == V and old[2] == new[2] == Z): tally('n=%d FORM' % n); continue
        X, Xp = old[1], new[1]; xs, ys = summ(X), summ(Xp)
        hi = lambda ts: all(not lt((t[0], t[1], Z), th) for t in ts)
        tally('n=%d hi=(%s,%s)' % (n, hi(xs), hi(ys)))
        if xs and ys[:len(xs) - 1] == xs[:-1] and len(ys) > len(xs) - 1:
            t = xs[-1]; Tp = ys[len(xs) - 1:]
            rel = 'eq' if Tp[0][0] == t[0] else ('lt' if lt(Tp[0][0], t[0]) else 'gt')
            tally('n=%d tail: |T\'|=%d sub %s' % (n, min(len(Tp), 3), rel))
        else: tally('n=%d tail: NOT REr' % n)
        arg = 'same' if xs == ys else ('lhd' if lhd(Xp, X) else ('lt' if lt(Xp, X) else 'ge'))
        cert = B.rclaim_cert(V, Xp, X)
        tally('n=%d arg=%s cert=%s path=%s' % (n, arg, cert, path))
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
        print('# done', f, flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
