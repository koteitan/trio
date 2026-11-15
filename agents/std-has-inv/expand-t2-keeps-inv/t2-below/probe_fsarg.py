"""t2-below, the seed part: is the argument X' of o_N(r) a member of the fundamental sequence of the argument X of
o_M(r)? (2026-11-16)   usage: CAP=6000 nice -n 15 python3 probe_fsarg.py NPROC SET.pkl ...
By case, for N = M[n] (n = 2, 3): 'fs' = there is a natural j in 0..n+JMAX (default 40) with ValidLt X j,
X' = fs X j and X' != init X (the hypothesis of seedRelN_of_fs, V3ABlwFsN.lean); the value j - n of the least j.
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
A = B.A
from probe_inv3_prefix import Z, fs, init
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_fields import case_of, mstr
from probe_svfs import validLt, natT
JMAX = int(os.environ.get('JMAX', '40'))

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
    old = C.o(r); X = old[1]
    for n in (2, 3):
        N = [tuple(c) for c in B.trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        new = CN.o(r)
        if new[0] != old[0]: cnt['%s FORM' % cs] += 1; continue
        Xp = new[1]
        js = [j for j in range(0, n + JMAX + 1) if fs(X, natT(j)) == Xp and validLt(X, natT(j))]
        ok = bool(js) and Xp != init(X)
        key = '%s fs member: %s' % (cs, ('yes, j-n = %d' % (js[0] - n)) if ok else 'no')
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), n)
    return cnt, ex

def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        try: c, e = one(M)
        except Exception as err:
            c = collections.Counter({'EXCEPTION': 1}); e = {'EXCEPTION': (len(M), mstr(M), repr(err)[:200])}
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
