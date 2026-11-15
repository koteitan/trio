"""Classification of the t = 0 seed frames for the proof route (2026-11-15, agent T0).
M below SRO, x = last column (a,0,0), r = P_0(x), g = P_0(r) (exists), p = P_0(g), N = M[n], n = 2, 3.
rho' = the valuation of M.take x.  Exact Lhd (tools/lhd_exact.py).
  drop at r: strong (o'(r) <| o(r)) or weak (o'(r) = psi_{w'}(0), w' < v(r))
  S1 (r counted at g): strong / weak with v(r) <= v(g) / weak with v(r) > v(g); the node Lhd and isOT in N
  S2 (r bump child of g): the old hypothesis O' <|= omega^G0, the sum-level fact omega^G0 + omega^G0' <| omega^(G0+1),
     the windows of AbsAt at g, and S2 itself
  S3 (g bump child of p): the old hypothesis o'(r) <| o(r), the sum-level fact omid + o'(r) <| o(r),
     the windows of AbsAt at p, and S3 itself
  absorb: every window of AbsAt at a bump-type column i < r, by position (g, p, above)
usage: CAP=6000 nice -n 15 python3 cls.py NPROC set1.pkl set2.pkl ..."""
from common import *
from pv2 import load
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), str(info)[:300])
    def see(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), str(info)[:300])
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][1] != 0 or M[x][2] != 0 or M[x] == (0, 0, 0): return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(0, x)
    if r is None: return cnt, ex
    cnt['t0 steps'] += 1
    g = C.e.par(0, r)
    T = Ctx(M[:x])
    if not T.ok: cnt['take eval fails'] += 1; return cnt, ex
    L = x - r
    strong = lhd(T.o(r), C.o(r))
    weak = (not strong)
    if weak:
        see('drop at r weak', (r,))
        note('weak: o\'(r) is a leaf psi_w\'(0) with w\' < v(r)', T.o(r)[1] == Z and T.o(r)[2] == Z and lt(T.o(r)[0], C.v(r)))
        note('weak: r = x - 1', r == x - 1)
    else: cnt['drop at r strong'] += 1
    p = C.e.par(0, g) if g is not None else None
    isS1 = g is not None and C.counted(g, r)
    isS2 = g is not None and M[r] == C.e.bump(g) and C.e12(g)
    isS3 = p is not None and C.e12(p) and M[g] == C.e.bump(p)
    if g is None: cnt['no g'] += 1
    for n in (2, 3):
        N = expand(M, n); CN = Ctx(N)
        if not CN.ok: cnt['N eval fails'] += 1; continue
        # absorption windows
        for i in range(r):
            if not C.e12(i): continue
            for q, WM in abs_windows(C, CN, i):
                pos = 'g' if i == g else ('p' if i == p else 'above')
                pos += (' S2' if (i == g and isS2) else '') + (' S3' if (i == p and isS3) else '')
                note('AbsAt window at %s' % pos, lhd(q, WM), (n, i))
        if g is None: continue
        if isS1:
            k = 'S1 strong' if strong else ('S1 weak v(r)<=v(g)' if le(C.v(r), C.v(g)) else 'S1 weak v(r)>v(g)')
            cnt[k] += 1
            note(k + ': node Lhd', lhd(CN.o(g), C.o(g)), (n, g))
            note(k + ': isOT', isOT(CN.o(g)), (n, g))
            note(k + ': first copy root counted in N', CN.counted(g, r), (n, g))
        if isS2:
            k = 'S2 strong' if strong else 'S2 weak'
            cnt[k] += 1
            ch = [c for c in C.ch(r) if c < x]
            G0 = sumN([C.o(c) for c in ch]); G0p = sumN([T.o(c) for c in T.ch(r)])
            note(k + ': old hyp O\' <|= omega^G0', lhdE(omega(G0p), omega(G0)), (n, g))
            note(k + ': sum fact', lhd(app(omega(G0), omega(G0p)), omega(app(G0, ONE))), (n, g))
            note(k + ': S2', lhd(CN.v(g), C.v(g)), (n, g))
        if isS3:
            k = 'S3 strong' if strong else 'S3 weak'
            cnt[k] += 1
            omid = CN.o(r)
            note(k + ': sum fact', lhd(app(omid, T.o(r)), C.o(r)), (n, p))
            note(k + ': S3', lhd(CN.v(p), C.v(p)), (n, p))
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
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            nm += len(data)
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('sets', [f.split('/')[-1] for f in sets], 'matrices', nm)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
