"""t2-below, group 4 (AbsWNxU, NotBumpKidXU with bnd = x): where and how the absorption is used (2026-11-15).

usage: CAP=6000 nice -n 15 python3 probe_abs.py NPROC SET.pkl ...

For each standard M < SRO of type t = 2, n = 2, 3, N = M[n], and each bump-type column i < x (e1 != 0, e2 != 0):
  W.rel   : bumpW_N(i) vs bumpW_M(i): eq / lt / gt
  for lt  : pos = where i sits: 'q' (i = P_0(x)), 'anc' (a proper ancestor of q in row 0), 'x-1', 'other'
            use = how AbsAt holds: 'vacuous' (no summand t of v(P_1 i) with omega^2 <= t, W_N <= t < W_M),
                  'lhd' (such summands exist and all are lhd W_M), 'FAIL' (AbsAt fails)
  for FAIL: shape = BadAbsShape / UpgAbsShape / none, and pos
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
import inv3v3_upg_inputs_audit_20261103 as U
A = B.A
from probe_inv3_prefix import Z, W2, lt, summ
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
    anc = set(); a = C.e.par(0, q)
    while a is not None: anc.add(a); a = C.e.par(0, a)
    def tally(k, info=None):
        key = '%s %s' % (cs, k); cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), str(info)[:200])
    for n in (2, 3):
        N = [tuple(c) for c in B.trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        for i in range(x):
            if M[i][1] == 0 or M[i][2] == 0: continue
            WM, WN = C.bumpW(i), CN.bumpW(i)
            rel = 'eq' if WM == WN else ('lt' if lt(WN, WM) else 'gt')
            cnt['%s W.rel %s' % (cs, rel)] += 1
            if rel == 'eq': continue
            pos = 'q' if i == q else ('r' if i == r else ('anc' if i in anc else ('x-1' if i == x - 1 else 'other')))
            if rel == 'gt': tally('W.gt pos=%s' % pos, (n, i)); continue
            ts = [t for t in summ(C.vOpt1(i)) if not lt(t, W2) and not lt(t, WN) and lt(t, WM)]
            if not ts: use = 'vacuous'
            elif all(lhd(t, WM) for t in ts): use = 'lhd'
            else:
                okB = U.bad_abs_shape(C, CN, i); okU, _ = U.upg_abs_shape(C, CN, i)
                use = 'FAIL shape=%s' % ('Bad' if okB else ('Upg' if okU else 'NONE'))
            tally('W.lt pos=%s use=%s' % (pos, use), (n, i))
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
