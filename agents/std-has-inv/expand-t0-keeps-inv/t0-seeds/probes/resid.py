"""The four residuals of t0-seeds in their Lean form (V3AT0S23.lean), exact Lhd (2026-11-15, agent T0).
M below SRO, x = last column (a,0,0), r = P_0(x), g = P_0(r), p = P_0(g), T = M.take x (valuation tau), N = M[n].
  T0S2Sum    (r bump child of g, rows 1,2 of g nonzero): omega^G0 + omega^G0' <| omega^(G0+1),
             G0 = sumN(o_M(k)), G0' = sumN(o_T(k)) over the children k of r in T
  T0S3Sum    (g bump child of p, rows 1,2 of p nonzero, not o_T(r) <| o_M(r)): omid + o_T(r) <| o_M(r)
             also the component form of lhd_sum_weak: every component of w' = v_T(r) at a level u <= w' is 0 or
             below a component of v_M(r)
  T0S2SumW   (S2 configuration and a child k < x of r with o_T(k) != o_M(k), not v_T(k) <|= v_M(k)): the same fact
  T0SeedAbsG (S2 configuration): AbsAt M N g for n = 2, 3 -- every summand q of v(P_1 g) with omega^2 <= q,
             W_N(g) <= q < W_M(g) satisfies q <| W_M(g)
  T0SeedAbsP (S3 configuration): the same at p
  T0SeedAbsDropG / T0SeedAbsDropP (V3AT0Abs.lean): the drop side at the seed column -- every summand q of v(P_1 i)
             with W_T(i) <= q < W_M(i) satisfies q <| W_M(i)   (the T-window; it contains the windows of AbsAt)
N is evaluated only if a summand q with omega^2 <= q < W_M exists (a necessary condition for a window).
usage: CAP=0 nice -n 15 python3 resid.py NPROC OUT.log set1.pkl ...   (appends one line per set to OUT.log)"""
from common import *
from pv2 import load
import ytosk_eval2 as Y2
from lhd_exact import comps as comps_x, tmax
def init(t):
    if not t: return Z
    a, b, c = t
    return Z if not c else (a, b, init(c))
def last(t):
    while t and t[2]: t = t[2]
    return t if not t else (t[0], t[1], Z)
def levels(t, acc):
    if not t: return
    acc.add(t[0]); levels(t[0], acc); levels(t[1], acc); levels(t[2], acc)
def comp_form(w, v):
    us = {Z}; levels(w, us); levels(v, us)
    for u in us:
        if lt(w, u): continue
        mb = tmax(comps_x(u, v))
        for e in comps_x(u, w):
            if not le(e, mb): return False
    return True
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        k2 = '%s=%s' % (key, ok); cnt[k2] += 1
        if (not ok) and (k2 not in ex or len(M) < ex[k2][0]): ex[k2] = (len(M), mstr(M), str(info)[:300])
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 2 or M[x][1] != 0 or M[x][2] != 0 or M[x] == (0, 0, 0): return cnt, ex
    e = Y2.Ev2(M)
    r = e.par(0, x)
    if r is None: return cnt, ex
    cnt['t0 steps'] += 1
    g = e.par(0, r)
    if g is None: return cnt, ex
    p = e.par(0, g)
    e12 = lambda i: M[i][1] != 0 and M[i][2] != 0
    isS2 = M[r] == e.bump(g) and e12(g)
    isS3 = p is not None and e12(p) and M[g] == e.bump(p)
    if not (isS2 or isS3): return cnt, ex
    C = Ctx(M)
    if not C.ok: cnt['eval fails'] += 1; return cnt, ex
    T = Ctx(M[:x])
    if not T.ok: cnt['take eval fails'] += 1; return cnt, ex
    strong = lhd(T.o(r), C.o(r))
    seedcols = []
    if isS2:
        cnt['S2 configurations'] += 1
        G0 = sumN([C.o(c) for c in C.ch(r) if c < x]); G0p = sumN([T.o(c) for c in T.ch(r)])
        note('T0S2Sum', lhd(app(omega(G0), omega(G0p)), omega(app(G0, ONE))), (r, g))
        cnt['S2: old strong form omega^G0\' <|= omega^G0 = %s' % lhdE(omega(G0p), omega(G0))] += 1
        wk = [k for k in C.ch(r) if k < x and T.o(k) != C.o(k) and not lhdE(T.v(k), C.v(k))]
        if wk:
            note('T0S2SumW (a child of r changes weakly)', lhd(app(omega(G0), omega(G0p)), omega(app(G0, ONE))), (r, g, wk))
            cnt['S2 weak child: is x-1 = %s' % (wk == [x - 1])] += 1
        else: cnt['S2: no weakly changed child of r'] += 1
        seedcols.append(('G', g))
    if isS3:
        cnt['S3 configurations'] += 1
        if strong: cnt['S3: drop at r strong'] += 1
        else:
            o = C.o(r); assert last(o[1]) == ONE
            omid = (o[0], init(o[1]), Z)
            note('T0S3Sum (weak drop at r)', lhd(app(omid, T.o(r)), o), (r, g, p))
            ot = T.o(r)
            leaf = ot[1] == Z and ot[2] == Z
            note('S3 weak: o_T(r) is a leaf', leaf, (r,))
            if leaf: note('S3 weak: component form', comp_form(ot[0], C.v(r)), (r,))
            cnt['S3 weak: r = x-1 = %s' % (r == x - 1)] += 1
        seedcols.append(('P', p))
    for nm, i in seedcols:
        WM = C.bumpW(i); WT = T.bumpW(i)
        tw = [q for q in summ(C.vOpt1(i)) if not lt(q, WT) and lt(q, WM)]
        if tw:
            k2 = 'T0SeedAbsDrop%s: nonempty T-window' % nm
            cnt[k2] += 1
            if k2 not in ex or len(M) < ex[k2][0]: ex[k2] = (len(M), mstr(M), str((i,)))
            note('T0SeedAbsDrop%s: every T-window summand q <| W_M' % nm, all(lhd(q, WM) for q in tw), (i,))
        else: cnt['T0SeedAbsDrop%s: T-window empty' % nm] += 1
        cand = [q for q in summ(C.vOpt1(i)) if not lt(q, W2) and lt(q, WM)]
        if not cand:
            cnt['T0SeedAbs%s: no summand of v(P_1) in [omega^2, W_M)' % nm] += 1; continue
        cnt['T0SeedAbs%s: a summand of v(P_1) in [omega^2, W_M)' % nm] += 1
        for n in (2, 3):
            N = expand(M, n); CN = Ctx(N)
            if not CN.ok: cnt['N eval fails'] += 1; continue
            win = abs_windows(C, CN, i)
            if not win: cnt['T0SeedAbs%s: window empty (n=%d)' % (nm, n)] += 1
            for q, W in win:
                note('T0SeedAbs%s: window summand q <| W_M' % nm, lhd(q, W), (n, i))
                k2 = 'T0SeedAbs%s: nonempty window' % nm
                cnt[k2] += 1
                if k2 not in ex or len(M) < ex[k2][0]: ex[k2] = (len(M), mstr(M), str((n, i)))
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
            for c, e in pool.imap_unordered(measure, data, chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            with open(outf, 'a') as fo:
                fo.write(json.dumps({'set': nm, 'matrices': len(data), 'cap': CAP, 'counts': dict(tot), 'examples': exs}) + '\n')
