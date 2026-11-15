"""Positions of the absorption windows of AbsAt at t = 0 (2026-11-15, agent T0).
For M below SRO with a t = 0 step (r = P_0(x), g = P_0(r), p = P_0(g)), N = M[n], n = 2, 3, and every bump-type
column i < r: the summands q of v(P_1 i) with omega^2 <= q, W_N(i) <= q < W_M(i) (the window of AbsAt).
Reports the position of i (g with r its bump child = the S2 seed column; p with g its bump child = the S3 seed column;
other), whether q <| W_M(i) (exact Lhd), and BadAbsShape / UpgAbsShape-like facts.
usage: CAP=20000 nice -n 15 python3 winpos.py NPROC set1.pkl ..."""
from common import *
from pv2 import load
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        k2 = '%s=%s' % (key, ok)
        if k2 not in ex or len(M) < ex[k2][0]: ex[k2] = (len(M), mstr(M), str(info)[:300])
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][1] != 0 or M[x][2] != 0 or M[x] == (0, 0, 0): return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(0, x)
    if r is None: return cnt, ex
    cnt['t0 steps'] += 1
    if not any(C.e12(i) for i in range(r)): return cnt, ex
    g = C.e.par(0, r)
    p = C.e.par(0, g) if g is not None else None
    isS2 = g is not None and M[r] == C.e.bump(g) and C.e12(g)
    isS3 = p is not None and C.e12(p) and M[g] == C.e.bump(p)
    if isS2: cnt['S2 steps'] += 1
    if isS3: cnt['S3 steps'] += 1
    for n in (2, 3):
        N = expand(M, n); CN = Ctx(N)
        if not CN.ok: cnt['N eval fails'] += 1; continue
        for i in range(r):
            if not C.e12(i): continue
            for q, WM in abs_windows(C, CN, i):
                pos = 'S2 seed g' if (i == g and isS2) else ('S3 seed p' if (i == p and isS3) else 'other')
                note('window at %s: AbsAt' % pos, lhd(q, WM), (n, i))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    nproc = int(sys.argv[1])
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[2:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}; nm = 0
    with Pool(nproc) as pool:
        for f in sets:
            if os.path.getsize(f) == 0: continue
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            nm += len(data)
            c0 = collections.Counter()
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c); c0.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print('set', f.split('/')[-1], len(data), dict((k, v) for k, v in c0.items() if 'window' in k or 'steps' in k), flush=True)
    print('matrices', nm)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
