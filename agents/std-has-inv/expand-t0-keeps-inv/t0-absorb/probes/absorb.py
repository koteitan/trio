"""t0-absorb field by field, and the route "drop side + monotonicity" (2026-11-15, agent T0).
M below SRO, x = last column (a,0,0), r = P_0(x), T = M.take x (valuation tau), N = M[n], n = 2, 3.
For every bump-type column i < r (rows 1 and 2 nonzero), W_M = bumpW M i, W_T = bumpW T i, W_N = bumpW N i:
  mono      : W_T <= W_N                      (T0BumpMono)
  A         : every summand q of v(P_1 i) with W_T <= q < W_M satisfies q <| W_M   (the drop-side absorption)
  AbsAt     : every summand q with omega^2 <= q, W_N <= q < W_M satisfies q <| W_M
  shapes    : BadAbsShape, UpgAbsShape (as in tmp/codex/inv3v3_upg_inputs_audit_20261103.py)
  T0AbsWeakRes : not A  ->  AbsAt or BadAbsShape or UpgAbsShape
  NotBumpKidXU : for a bad column i (not AbsAt, a shape holds) and for an upgrader of an upgrade-shape column:
                 the parent m is not a bump child of its parent
Positions: 'S2 seed' (i = g, r its bump child), 'S3 seed' (i = p, g its bump child), 'other'.
usage: CAP=3000 nice -n 15 python3 absorb.py NPROC OUT.log set1.pkl ..."""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds/probes')
from common import *
from pv2 import load
from lhd_exact import comps as comps_x, indices
def bad_abs_shape(C, CN, i):
    m = C.e.par(0, i)
    if m is None or C.e.par(1, i) != m: return False
    if C.CL(i) or CN.CL(i): return False
    clm, cln = C.CL(m), CN.CL(m)
    if not clm or clm[-1] != i or cln != clm: return False
    if any(CN.o(d) != C.o(d) for d in clm[:-1]): return False
    if CN.v(m) != C.v(m): return False
    return all(C.upg(j) != i for j in range(len(C.M)))
def upg_abs_shape(C, CN, i):
    m = C.e.par(0, i)
    if m is None or C.e.par(1, i) != m or C.CL(i) or CN.CL(i): return False
    if i in C.CL(m): return False
    ups = [j for j in range(len(C.M)) if C.upg(j) == i]
    if len(ups) != 1: return False
    c = ups[0]
    if any(C.upg(j) == c for j in range(len(C.M))): return False
    p = C.e.par(0, c)
    if p is None or C.CL(c) or CN.CL(c): return False
    for a in (m, p):
        q = C.e.par(0, a)
        if q is not None and tuple(C.M[a]) == tuple(C.e.bump(q)): return False
    us = {Z}; indices(C.v(m), us); indices(CN.o(c), us)
    for u in us:
        for g in comps_x(u, C.v(m)):
            if not lt(g, CN.o(c)): return False
    return True
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        k2 = '%s=%s' % (key, ok); cnt[k2] += 1
        if (not ok) and (k2 not in ex or len(M) < ex[k2][0]): ex[k2] = (len(M), mstr(M), str(info)[:300])
    def see(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), str(info)[:300])
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 2 or M[x][1] != 0 or M[x][2] != 0 or M[x] == (0, 0, 0): return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(0, x)
    if r is None: return cnt, ex
    cols = [i for i in range(r) if C.e12(i)]
    cnt['t0 steps'] += 1
    if not cols: return cnt, ex
    T = Ctx(M[:x])
    if not T.ok: cnt['take eval fails'] += 1; return cnt, ex
    g = C.e.par(0, r); p = C.e.par(0, g) if g is not None else None
    isS2 = g is not None and M[r] == C.e.bump(g) and C.e12(g)
    isS3 = p is not None and C.e12(p) and M[g] == C.e.bump(p)
    A = {}
    for i in cols:
        WM, WT = C.bumpW(i), T.bumpW(i)
        pos = 'S2 seed' if (i == g and isS2) else ('S3 seed' if (i == p and isS3) else 'other')
        if WT == WM: cnt['column: W_T = W_M'] += 1
        else: cnt['column: W_T != W_M (%s)' % pos] += 1
        note('W_T <= W_M', le(WT, WM), (i,))
        tw = [q for q in summ(C.vOpt1(i)) if not lt(q, WT) and lt(q, WM)]
        if tw: see('T-window nonempty (%s)' % pos, (i,))
        A[i] = all(lhd(q, WM) for q in tw)
        if not A[i]: see('not A (%s)' % pos, (i,))
    for n in (2, 3):
        N = expand(M, n); CN = Ctx(N)
        if not CN.ok: cnt['N eval fails'] += 1; continue
        bad = {}; upgs = {}
        for i in cols:
            WM, WT, WN = C.bumpW(i), T.bumpW(i), CN.bumpW(i)
            pos = 'S2 seed' if (i == g and isS2) else ('S3 seed' if (i == p and isS3) else 'other')
            note('T0BumpMono W_T <= W_N', le(WT, WN), (n, i))
            note('W_N <= W_M', le(WN, WM), (n, i))
            nw = [q for q in summ(C.vOpt1(i)) if not lt(q, W2) and not lt(q, WN) and lt(q, WM)]
            if nw: see('N-window nonempty (%s)' % pos, (n, i))
            absat = all(lhd(q, WM) for q in nw)
            if nw: note('AbsAt at a nonempty N-window (%s)' % pos, absat, (n, i))
            if not A[i]:
                bs = bad_abs_shape(C, CN, i); us = upg_abs_shape(C, CN, i)
                note('T0AbsWeakRes (not A -> AbsAt or shape)', absat or bs or us, (n, i))
                cnt['not A: AbsAt=%s BadAbsShape=%s UpgAbsShape=%s (%s)' % (absat, bs, us, pos)] += 1
            if not absat:
                bs = bad_abs_shape(C, CN, i); us = upg_abs_shape(C, CN, i)
                note('AbsWNxU (AbsAt or shape)', bs or us, (n, i))
                if bs: bad[i] = 'X'
                elif us: bad[i] = 'U'
        badset = set(bad)
        for i, k_ in list(bad.items()):
            if k_ == 'U':
                for j in range(len(M)):
                    if C.upg(j) == i: badset.add(j)
        for i in badset:
            mm = C.e.par(0, i); pp = C.e.par(0, mm) if mm is not None else None
            note('NotBumpKidXU', not (pp is not None and M[mm] == C.e.bump(pp)), (n, i))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    nproc = int(sys.argv[1]); outf = sys.argv[2]
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[3:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    done = set()
    if os.path.exists(outf):
        for line in open(outf):
            try: done.add(json.loads(line)['set'])
            except Exception: pass
    with Pool(nproc) as pool:
        for f in sets:
            nm = f.split('/')[-1]
            if nm in done or os.path.getsize(f) == 0: continue
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            tot = collections.Counter(); exs = {}
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            with open(outf, 'a') as fo:
                fo.write(json.dumps({'set': nm, 'matrices': len(data), 'cap': CAP, 'counts': dict(tot), 'examples': exs}) + '\n')
