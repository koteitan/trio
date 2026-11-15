"""frame-holds: HFrameV3 (WfExQ2.lean) field by field, in the present Lean forms, on N = each matrix of a set.

usage: nice -n 15 python3 probe_fields.py OUT.json CAP NPROC SETFILE...
  CAP = 0: the whole set; CAP > 0: a random sample of CAP matrices (seed 11).
  env LIVEONLY=1: only the live fields (adsx, aus, tplosx, leaf; leafw is computed with leaf).
  env LEAFFAST=1 (with LIVEONLY=1): only the leaf pairs of TP1LeafG / TP1WLeafG and the shape form (sum-prefix).

Fields (N, sigma = evaluator of N, seed = o_{N.take x}(r), x = |N| - 1, the frame is t = 1: e1(x) != 0, e2(x) = 0,
r = P_1(x), o(r) = psi_mu(b)):
 LIVE (consumed by qn_carrierV3 -> WfQnA18.t1_main_vlocSX3; see draft_deps.lean):
  adsx     AbsDSX  (WfQnE2)       q != r frame
  aus      AbsUS   (V3SeedFields) q != r frame
  tplosx   TPLoSX  (WfQnE2)       q != r frame
  leaf     TP1LeafG (V3TP1CutG)   every frame (i, c) of N
  tp1D     TP1C at the frames (i, c), i < x, i and c in D (q != r frame): B < fsD(y, psi_{holeLev y}(1))
  tp1S     the same frames at the seed: B < fsD(y, seed)  (the form WfQnH3.hW_of_TP1_0 passes on, m = 0)
  leafS    TP1LeafS (V3AFrTP1L): the limit leaf pairs at those frames at the seed: s < fsD(k, seed)
  holedomU, holedomB  HoleDomU, HoleDomB (V3AFrHole): for a D v call i whose absorbing term (last v(upg i), resp.
           bumpW i) is the hole Omega_{mu+1}, and a summand psi_mu(c) of v(P_1 i): c is at most a component of sigma
           at the level mu, where seed = psi_mu(sigma).   holedom: the same at every D v call (false)
 DEAD (never read by a live theorem):
  tploq, auw0, trigs, tplon, adn0  q = r frame;  leafw.succ, leafw.lim = TP1WLeafG
Classification of the live instances ('<field>|<class>' counters):
  adsx / aus : W = psi_a(b) the absorbing term, t the summand of v(P_1 i) with t < W.
     'sub<'   t < psi_a(0)          (then t < fsD(W, seed) whenever fsD keeps the subscript a)
     'sub='   psi_a(0) <= t < W     (the argument of t lies in the gap or below)
     and whether W = o(r) ('W=A') or not.
  tplosx / leaf : s the subscript, a (resp. k) the limit subscript with a hole: 's<a[0]' if s < fsD(a, 0), else
     's<a[1]' if s < fsD(a, 1), else 'needs-seed'.
"""
import sys, os, json, collections, random, time
for p in ['/home/koteitan/proofs/trio/tmp/wf/WfExQ', '/home/koteitan/proofs/trio/tmp/wf/WfInvX',
          '/home/koteitan/proofs/trio/tools', '/home/koteitan/proofs/trio/tmp/wf/WfReM',
          '/home/koteitan/proofs/trio/tmp/codex', '/home/koteitan/proofs/trio/tmp/t0/probes']:
    if p not in sys.path: sys.path.append(p)
import audit as A
from audit import ctx
import audit3 as A3
import probe_inv2 as I
import probe_frame7 as R
import probe_trigs0 as G
from probe_inv3_prefix import (Z, ONE, lt, le, fs, fsD, summ, ohole, holelev, cof, notNode, split, succ, last,
                               isSucc, spa, sumN)
import ytosk_eval as Y
from probe_leafg import cpairs

SRO = [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0)]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def pfx(s, k):
    """k = app(s, tail) with tail != 0 (s a proper sum-prefix of k)."""
    while s:
        if not k or (s[0], s[1]) != (k[0], k[1]): return False
        s = s[2]; k = k[2]
    return bool(k)
def domcls(t, W, mu, seed):
    """For the absorbing term W = Omega_{mu+1} (the hole) and a summand t = psi_a(c) < W: why t < seed = psi_mu(sigma).
    'sub<mu' : a < mu;  'dom' : a = mu and c <= some component of sigma at the level mu (then t < seed by
    V3AFrTerm.lt_seed_of_dom);  'nodom' : a = mu and no such component."""
    if W != (succ(mu), Z, Z) or not seed or seed[0] != mu or seed[2] != Z: return None
    a, c, _ = t
    if lt(a, mu): return 'sub<mu'
    if a != mu: return 'sub>mu'
    from probe_inv3_prefix import comps
    return 'dom' if any(le(c, g) for g in comps(mu, seed[1])) else 'nodom'
def gapcls(c, b):
    """c < b : how c sits below the argument b with a hole."""
    if pfx(c, b): return 'pfx'
    if lt(c, fsD(b, Z)): return '<b[0]'
    if lt(c, fsD(b, ONE)): return '<b[1]'
    return 'gap'

def live(M, C, note, cls):
    n = len(M)
    # the calls of D when the last column has type t = 1, q != r (for the tag 'Dframe' of the leaf pairs)
    DQN = None
    FAST = bool(os.environ.get('LEAFFAST'))    # only the leaf pairs (TP1LeafG, its shape form, TP1WLeafG)
    if not FAST and n >= 2 and M[n - 1][1] != 0 and M[n - 1][2] == 0:
        r0 = C.e.par(1, n - 1)
        if r0 is not None and C.e.par(0, n - 1) != r0:
            DQN = A._dep(C, n - 1)
            T0 = ctx(M[:n - 1])
            seedQN = T0.o(r0) if T0.ok else None
    # TP1LeafG / TP1WLeafG : every frame
    for i in range(n):
        vi = C.v(i); cl = C.CL(i)
        for idx, c in enumerate(cl):
            o = C.o(c)
            if not o or o[2] != Z: continue
            s, y, _ = o
            B = spa(vi, sumN([C.o(d) for d in cl[:idx]]))
            if B == Z or not lt(B, y) or not lt((vi, Z, Z), (s, y, Z)): continue
            if split(y, (succ(s), Z, Z))[1] != Z or not ohole(y): continue
            eta = (holelev(y), ONE, Z)
            w = cof(y)[0] == 'omega'
            for (t1, k) in cpairs(B, y):
                if t1 == s and not isSucc(k) and ohole(k) and lt(s, k):
                    ok = lt(s, fsD(k, eta))
                    note('leaf', ok, (i, c, Y.tstr(s), Y.tstr(k)))
                    cls('leaf', 's<k[0]' if lt(s, fsD(k, Z)) else ('s<k[1]' if lt(s, fsD(k, ONE)) else 'needs-eta'))
                    cls('leaf', 'last' if idx == len(cl) - 1 and i == C.e.par(0, n - 1) else 'inner')
                    cls('leaf', 'P:' + ('pfx' if pfx(s, k) else 'nonpfx'))
                    if DQN is not None and (True, i) in DQN and (True, c) in DQN:
                        cls('leaf', 'Dframe (t=1, q!=r)')
                        if seedQN is not None:      # TP1LeafS: the limit leaves at the seed, frames of D
                            note('leafS', lt(s, fsD(k, seedQN)), (i, c, Y.tstr(s), Y.tstr(k)))
                    if w: note('leafw.lim', lt(s, fsD(k, ONE)), (i, c))
                if w and isSucc(k) and lt(t1, k):
                    note('leafw.succ', lt((t1, Z, Z), ONE), (i, c))
    x = n - 1
    if FAST or x < 1 or M[x][1] == 0 or M[x][2] != 0: return
    r = C.e.par(1, x)
    if r is None: return
    q0 = C.e.par(0, x)
    Aor = C.o(r)
    if Aor == Z or Aor[2] != Z: return
    if q0 == r: return
    T = ctx(M[:x])
    if not T.ok: note('internal.seed_eval', False, ()); return
    seed = T.o(r)
    mu, br, _ = Aor
    D = A._dep(C, x)
    cls('frame', 'qn')
    EM = (mu, ((succ(mu), Z, Z)), Z)          # E = psi_mu(Omega_{mu+1}) <= seed (seed_arg_ge)
    cls('frame', 'seed>=E' if le(EM, seed) else 'seed<E')
    A0 = fsD(Aor, Z) if ohole(Aor) else None   # o(r) with its hole filled by 0: a value of N only
    if A0 is None: cls('frame', 'o(r) without OHole')
    else: cls('frame', 'A0:' + ('seed=A0' if seed == A0 else ('A0<seed' if lt(A0, seed) else 'A0>seed')))
    for i in range(x):
        if (True, i) not in D: continue
        vi = C.v(i); cl = C.CL(i)
        for idx, c in enumerate(cl):
            if (True, c) not in D: continue
            o = C.o(c)
            if not o or o[2] != Z: continue
            s, y, _ = o
            B = spa(vi, sumN([C.o(d) for d in cl[:idx]]))
            if not lt(B, y) or not lt((vi, Z, Z), (s, y, Z)): continue
            note('tp1S', lt(B, fsD(y, seed)), (i, c, Y.tstr(B), Y.tstr(y)))      # TP1S (V3AFrTP1S): no OHole premise
            if not ohole(y): cls('tp1S', 'y without OHole'); continue
            note('tp1D', lt(B, fsD(y, (holelev(y), ONE, Z))), (i, c))
            if holelev(y) != mu: cls('tp1D', 'holeLev y != mu')
            cls('tp1D', 'B=0' if B == Z else ('B prefix of y' if pfx(B, y) else 'B other'))
    from probe_inv3_prefix import comps as _comps
    _cs = _comps(mu, seed[1]) if seed and seed[0] == mu and seed[2] == Z else None
    for i in range(x):
        if (False, i) not in D: continue
        if _cs is not None:                      # HoleDom (V3AFrHole): summands psi_mu(c) of v(P_1 i), i a D v call
            HOLE = (succ(mu), Z, Z)
            ku = C.upg(i)
            isU = ku is not None and last(C.v(ku)) == HOLE          # HoleDomU: upgrade call, last v(k) = the hole
            isB = C.e12(i) and C.bumpW(i) == HOLE                    # HoleDomB: bump call, bump term = the hole
            for t in summ(C.vOpt1(i)):
                if t[0] == mu:
                    ok = any(le(t[1], g) for g in _cs)
                    note('holedom', ok, (i, Y.tstr(t)))              # without the restriction (false)
                    if isU: note('holedomU', ok, (i, Y.tstr(t)))
                    if isB: note('holedomB', ok, (i, Y.tstr(t)))
        k = C.upg(i)
        if k is not None:
            W = last(C.v(k))
            if ohole(W) and holelev(W) == mu:
                F = fsD(W, seed)
                for t in summ(C.vOpt1(i)):
                    if lt(t, W):
                        note('aus', lt(t, F), (i, k, Y.tstr(t), Y.tstr(W)))
                        dc = domcls(t, W, mu, seed)
                        if dc: cls('aus', 'H:hole ' + dc)
                        cls('aus', 'E:' + ('ok at E' if lt(t, fsD(W, EM)) else 'needs more than E'))
                        if A0 is not None: cls('aus', 'A0:' + ('ok at A0' if lt(t, fsD(W, A0)) else 'needs more than A0'))
                        cls('aus', 'S:' + ('seed>=E' if le(EM, seed) else 'seed<E'))
                        cls('aus', ('sub<' if lt(t, (W[0], Z, Z)) else 'sub=') + (' W=A' if W == Aor else ' W!=A'))
                        if W[1] == Z: cls('aus', 'G:W=Om_a ' + ('t<W[0]' if lt(t, fsD(W, Z)) else ('t<W[1]' if lt(t, fsD(W, ONE)) else 'gap')))
                        elif not lt(t, (W[0], Z, Z)): cls('aus', 'G:sub= ' + gapcls(t[1], W[1]))
        if C.e12(i):
            W = C.bumpW(i)
            if ohole(W) and holelev(W) == mu:
                F = fsD(W, seed); bs = None
                for t in summ(C.vOpt1(i)):
                    if lt(t, W):
                        ok = lt(t, F)
                        note('ads.old', ok, (i,))
                        if not ok:
                            if bs is None: bs = A3.bad_shape(C, i)
                            cls('adsx', 'bad-disjunct')
                            ok = bs and W == Aor
                        else:
                            cls('adsx', ('sub<' if lt(t, (W[0], Z, Z)) else 'sub=') + (' W=A' if W == Aor else ' W!=A'))
                            if W[1] == Z: cls('adsx', 'G:W=Om_a ' + ('t<W[0]' if lt(t, fsD(W, Z)) else ('t<W[1]' if lt(t, fsD(W, ONE)) else 'gap')))
                            elif not lt(t, (W[0], Z, Z)): cls('adsx', 'G:sub= ' + gapcls(t[1], W[1]))
                        note('adsx', ok, (i, Y.tstr(t), Y.tstr(W)))
                        if lt(t, F): cls('adsx', 'E:' + ('ok at E' if lt(t, fsD(W, EM)) else 'needs more than E'))
                        if lt(t, F) and A0 is not None: cls('adsx', 'A0:' + ('ok at A0' if lt(t, fsD(W, A0)) else 'needs more than A0'))
                        dc = domcls(t, W, mu, seed)
                        if dc and lt(t, F): cls('adsx', 'H:hole ' + dc)
    bad = None
    for c in range(x):
        if (True, c) not in D: continue
        o = C.o(c)
        if o == Z: continue
        s, y, _ = o
        l = last(y)
        if not (l and l[1] == Z and not isSucc(l[0]) and ohole(l[0]) and holelev(y) == mu
                and split(y, (succ(s), Z, Z))[1] == Z): continue
        a = l[0]
        ok = not lt((fsD(a, seed), Z, Z), (succ(s), Z, Z))
        note('tplos.old', ok, (c,))
        if not ok:
            cls('tplosx', 'bad-disjunct')
            if bad is None:
                bad = [i for i in range(x) if (False, i) in D and C.e12(i) and A3.bad_shape(C, i)
                       and C.bumpW(i) == Aor]
            ok = any(A3.anc0(C, c, C.e.par(0, i)) and a == Aor and not lt(C.vOpt1(i), s) for i in bad)
        else:
            cls('tplosx', 's<a[0]' if lt(s, fsD(a, Z)) else ('s<a[1]' if lt(s, fsD(a, ONE)) else 'needs-seed'))
            cls('tplosx', 'c=x-1' if c == x - 1 else ('c=q' if c == q0 else ('c=r' if c == r else 'c other')))
            cls('tplosx', 'P:' + gapcls(s, a))
            cls('tplosx', 'E:' + ('ok at E' if lt(s, fsD(a, EM)) else 'needs more than E'))
            if A0 is not None: cls('tplosx', 'A0:' + ('ok at A0' if lt(s, fsD(a, A0)) else 'needs more than A0'))
        note('tplosx', ok, (c, Y.tstr(s), Y.tstr(a)))

def measure(M):
    M = [tuple(c) for c in M]
    cnt = collections.Counter(); ex = {}
    cnt['input'] += 1
    if not list(M) < SRO: cnt['outside_SRO'] += 1; return cnt, ex
    C = ctx(M)
    if not C.ok: cnt['eval_failed'] += 1; return cnt, ex
    cnt['measured'] += 1
    seen = set()
    def note(f, ok, info):
        cnt[f + '.cases'] += 1
        if f not in seen: seen.add(f); cnt[f + '.mats'] += 1
        if not ok:
            cnt[f + '.fail'] += 1
            if f + '.fail' not in ex or len(M) < ex[f + '.fail'][0]: ex[f + '.fail'] = (len(M), ms(M), repr(info)[:300])
        elif f not in ex or len(M) < ex[f][0]:
            ex[f] = (len(M), ms(M), repr(info)[:300])
    def cls(f, k):
        cnt[f + '|' + k] += 1
        key = f + '|' + k
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), ms(M), '')
    try:
        live(M, C, note, cls)
        if os.environ.get('LIVEONLY'): return cnt, ex
        A3.newfields(M, lambda f, ok, info: note(f, ok, info) if f in ('adn0', 'tploq') else None)
        cc, ee = R.measure(M)
        for k, f in (('AbsUW0', 'auw0'), ('TPLoN', 'tplon')):
            c = cc.get(k + '.cases', 0)
            if c:
                cnt[f + '.cases'] += c; cnt[f + '.mats'] += 1
                if cc.get(k + '.failures', 0):
                    cnt[f + '.fail'] += cc[k + '.failures']; ex.setdefault(f + '.fail', (len(M), ms(M), repr(ee.get(k))[:300]))
        cc, ee = G.measure_trigS0(M)
        c = cc.get('TrigS0.cases', 0)
        if c:
            cnt['trigs.cases'] += c; cnt['trigs.mats'] += 1
            if cc.get('TrigS0.failures', 0):
                cnt['trigs.fail'] += cc['TrigS0.failures']; ex.setdefault('trigs.fail', (len(M), ms(M), repr(ee.get('TrigS0'))[:300]))
    except Exception as e:
        cnt['exception'] += 1; ex.setdefault('exception', (len(M), ms(M), repr(e)[:300]))
    return cnt, ex

def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        c, e = measure(M)
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    out = sys.argv[1]; cap = int(sys.argv[2]); npr = int(sys.argv[3])
    res = {}
    if os.path.exists(out): res = json.load(open(out))
    for f in sys.argv[4:]:
        name = os.path.basename(f)
        key = '%s@%d' % (name, cap)
        if key in res: continue
        t0 = time.time()
        mats = A.load(f)
        total = len(mats)
        if cap and total > cap:
            random.seed(11); mats = random.sample(list(mats), cap)
        cnt = collections.Counter(); ex = {}
        with Pool(npr) as pool:
            for c, e in pool.imap_unordered(work, (mats[i:i + 25] for i in range(0, len(mats), 25))):
                cnt.update(c)
                for k, v in e.items():
                    if k not in ex or v[0] < ex[k][0]: ex[k] = v
        res[key] = {'set': f, 'total': total, 'n': len(mats), 'sec': round(time.time() - t0),
                    'cnt': dict(sorted(cnt.items())), 'ex': ex}
        json.dump(res, open(out, 'w'), indent=1)
        print(key, 'n', len(mats), 'sec', round(time.time() - t0),
              {k: v for k, v in sorted(cnt.items()) if k.endswith('.fail') or 'exception' in k or 'internal' in k},
              flush=True)
        del mats
