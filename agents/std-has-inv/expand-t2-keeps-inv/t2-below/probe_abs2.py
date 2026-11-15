"""t2-below, group 4: why AbsAt is vacuous (2026-11-15).
usage: CAP=6000 nice -n 15 python3 probe_abs2.py NPROC SET.pkl ...
For each bump-type column i < x of M (t = 2 step), with the summands t >= omega^2 of v(P_1 i):
  M.noabs : every such t has W_M(i) <= t (no summand of v(P_1 i) is absorbed by W_M(i)); an M-only property
  for N = M[n] with W_N(i) < W_M(i): cls = 'A' (all t >= W_M), 'B' (some t < W_N, none in [W_N, W_M)), 'C' (some t in [W_N, W_M))
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
A = B.A
from probe_inv3_prefix import Z, W2, lt, summ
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
    for i in range(x):
        if M[i][1] == 0 or M[i][2] == 0: continue
        WM = C.bumpW(i)
        big = [t for t in summ(C.vOpt1(i)) if not lt(t, W2)]
        tally('M.noabs=%s' % all(not lt(t, WM) for t in big), i)
    for n in (2, 3):
        N = [tuple(c) for c in B.trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        for i in range(x):
            if M[i][1] == 0 or M[i][2] == 0: continue
            WM, WN = C.bumpW(i), CN.bumpW(i)
            if not lt(WN, WM): continue
            big = [t for t in summ(C.vOpt1(i)) if not lt(t, W2)]
            if any(not lt(t, WN) and lt(t, WM) for t in big): cls = 'C'
            elif any(lt(t, WN) for t in big): cls = 'B'
            else: cls = 'A'
            tally('W.lt cls=%s' % cls, (n, i))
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
