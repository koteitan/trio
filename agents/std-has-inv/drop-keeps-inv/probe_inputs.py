"""drop-keeps-inv: the five inputs of the drop lemma (DropInputsV3, V3DropV3.lean), field by field, in the present
Lean form.  M below SRO, len >= 2, x = |M| - 1, rho = values of M (C), rho' = values of M.take x (T).
  hard  HardArg (V3DropStrong.lean)     vst  VSmallNew (V3DropMain.lean)
  wsS   BumpWeakShapeSrcB (V3BumpDropB) wsC  WeakCS2 (WfDrE1.lean)       (ws = wsS and wsC)
  ab    BumpAbsCB2 (WfSdH4.lean)        ua   the field ua of DropInputsV3
Each instance (premises true) is counted under '<field>.cases' and a class key; a failure under '<field>.FAIL'.
usage: nice -n 15 python3 probe_inputs.py [CAP=n] SETNAME...   (set names = basenames in inv3v3_inputs_sets_20261101.json;
       'ALLSMALL' = every set file below 100 MB)"""
import sys, json, collections, os, random, time
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, isOT, spa, sumN
from lhd_exact import lhd, lhdE, comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms; summ = invd.summ
Om = D.Om; hi = D.hi; H = D.H

def probe(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 2: return cnt, ex
    C = Ctx(M); T = Ctx(M[:-1]); x = len(M) - 1; n = len(M)
    if not (C.ok and T.ok): cnt['evalfail'] += 1; return cnt, ex
    cnt['n'] += 1
    t = 2 if M[x][2] else (1 if M[x][1] else 0)
    cnt['n.t%d' % t] += 1
    def X(tag, info=''):
        cnt[tag] += 1
        if tag not in ex or len(M) < ex[tag][0]: ex[tag] = (len(M), ms(M), str(info)[:300])
    par0 = lambda i: C.e.par(0, i); par1 = lambda i: C.e.par(1, i)
    vOpt = lambda p: C.v(p) if p is not None else Z
    bump = lambda i: (M[i][0] + 1, M[i][1], 1)
    def nbpar(i):
        p = par0(i)
        if p is None: return True
        g = par0(p); return g is None or M[p] != bump(g)
    def strong(V, W): return all(not lt(r, W) or lhd(r, W) for r in summ(V))
    def wcsp2(i, w): return D.CS(w) or pv2.WCS2(vOpt(par0(i)), w)
    k1 = C.upg(x - 1) if x >= 1 else None
    def upgbad_xm1():
        if k1 is None: return False
        V = vOpt(par1(x - 1)); return any(not strong(V, W) for W in invd.decomps(V, C.v(k1)))
    UB = upgbad_xm1()
    p1 = par0(x - 1) if x >= 1 else None; g1 = par0(p1) if p1 is not None else None
    bpar = g1 is not None and M[p1] == bump(g1)
    badpos = bpar and invd.anc0(C, g1, x)
    def cntx(i):
        cc = [c for c in C.ch(i) if C.counted(i, c)]
        if not cc: return True
        if not all(c == x for c in cc): return False
        return (nbpar(i) and i == x - 1 and UB) or (UB and badpos)
    def wkva(a, b): return lt(a, b) and le(ONE, a) and isOT(a)
    p0x = par0(x); xparnb = True
    if p0x is not None:
        g = par0(p0x)
        if g is not None and M[p0x] == bump(g): xparnb = False
    vx0 = (C.v(x) == Z)
    # where the change enters: x - 1 loses its upgrade to x / to an ancestor of x; x under a bump child; x counted
    upx = 'u1' if k1 == x else ('uA' if k1 is not None else 'u0')
    cls = 't%d.%s' % (t, upx)
    # ---- hard, vst: frames of M.take x
    for i in range(x):
        cl = [d for d in T.ch(i) if T.counted(i, d)]
        if not cl: continue
        cs = cl[-1]; Lc = cl[:-1]; vi = C.v(i)
        B = spa(vi, sumN([C.o(d) for d in Lc]))
        oc, oc1 = C.o(cs), T.o(cs); vc, vc1 = C.v(cs), T.v(cs)
        def trig(s, y): return lt(B, y) and lt(Om(vi), (s, y, Z))
        if oc and oc1 and oc[2] == Z and oc1[2] == Z and oc[0] == oc1[0]:
            s, y, y1 = oc[0], oc[1], oc1[1]
            if lt(vi, s) and trig(s, y1) and trig(s, y) and lt(hi(s, y1), hi(s, y)):
                bad = [g for g in comps(vi, y1) if not le(g, H(s, y1))]
                cnt['hard.cases'] += 1; cnt['hard.cases.' + cls] += 1
                cnt['hard.cases.cs=x-1:%d' % (cs == x - 1)] += 1
                if comps(vi, y1): cnt['hard.nonempty'] += 1
                if bad: X('hard.FAIL', (i, cs))
        if vc1 != vc:
            cv = comps(vi, vc1)
            bad = [g for g in cv if not (le(g, Om(vc1)) or le(g, B))]
            cnt['vst.cases'] += 1; cnt['vst.cases.' + cls] += 1
            cnt['vst.cases.cs=x-1:%d' % (cs == x - 1)] += 1
            if cv: cnt['vst.nonempty'] += 1
            if any(not le(g, Om(vc1)) for g in cv): cnt['vst.needsB'] += 1
            # is it implied by VSmallF-like facts of the old value? comps of v'(cs) dominated by comps of v(cs)?
            co = comps(vi, vc)
            if all(any(le(g, d) for d in co) for g in cv): cnt['vst.dom_by_old_comps'] += 1
            elif all(le(g, Om(vc1)) or any(le(g, d) for d in co) for g in cv): cnt['vst.dom_by_old_or_Om'] += 1
            else: X('vst.not_dom_by_old', (i, cs))
            if bad: X('vst.FAIL', (i, cs))
    # ---- wsS: BumpWeakShapeSrcB
    for i in range(n):
        if not C.e12(i): continue
        if not (x in C.ch(i) and C.counted(i, x)): continue
        for j in C.ch(i):
            if M[j] != bump(i): continue
            for k in C.ch(j):
                o = C.o(k)
                if not (o and o[0] != Z and o[2] == Z): continue
                a1 = k == x and C.ch(j) == [x] and not lhdE(T.v(i), C.v(i))
                a2 = k < x and T.o(k) != o and not lhdE(T.v(k), C.v(k))
                if a1 or a2:
                    cnt['wsS.cases'] += 1; cnt['wsS.cases.' + cls] += 1
                    if not (UB and badpos): X('wsS.FAIL', (i, j, k))
    # premise without the last two guards (x counted child of i), to see how often the weak source occurs at all
    for i in range(n):
        if not C.e12(i): continue
        for j in C.ch(i):
            if M[j] != bump(i): continue
            for k in C.ch(j):
                o = C.o(k)
                if not (o and o[0] != Z and o[2] == Z): continue
                a1 = k == x and C.ch(j) == [x] and not lhdE(T.v(i), C.v(i))
                a2 = k < x and T.o(k) != o and not lhdE(T.v(k), C.v(k))
                if a1: cnt['wsS.weaksrc.k=x'] += 1
                if a2: cnt['wsS.weaksrc.k<x'] += 1
    # ---- wsC: WeakCS2
    for i in range(x):
        if lhdE(T.v(i), C.v(i)): continue
        cnt['wsC.cases'] += 1; cnt['wsC.cases.' + cls] += 1
        cnt['wsC.cases.i=x-1:%d' % (i == x - 1)] += 1
        if D.CS(T.v(i)): cnt['wsC.byCS'] += 1
        if not wcsp2(i, T.v(i)): X('wsC.FAIL', i)
    # ---- ab: BumpAbsCB2
    for i in range(n):
        if not C.e12(i): continue
        bj = [j for j in C.ch(i) if M[j] == bump(i)]
        if not all(C.ch(j) != [x] or vx0 for j in bj): continue
        sg = True
        for jl in (T.ch(i) if i < x else []):
            if M[jl] != bump(i): continue
            if not D.BRelS(D.sumN([T.o(k) for k in T.ch(jl)]), D.sumN([C.o(k) for k in C.ch(jl)])): sg = False; break
        if not (sg or xparnb or vx0): continue
        cnt['ab.guard'] += 1
        W = C.bumpW(i); W1 = T.bumpW(i) if i < x else Y.omega(ONE)
        rs = [r for r in summ(vOpt(par1(i))) if not lt(r, W1) and lt(r, W)]
        if not rs: continue
        cnt['ab.cases'] += 1; cnt['ab.cases.' + cls] += 1
        cnt['ab.cases.W1=W:%d' % (W1 == W)] += 1
        if all(lhd(r, W) for r in rs): cnt['ab.strong'] += 1; continue
        cnt['ab.absfail'] += 1
        if i >= x: X('ab.FAIL.i=x', i); continue
        a, b = T.v(i), C.v(i)
        if wkva(a, b) and wcsp2(i, a) and cntx(i): cnt['ab.weak'] += 1
        else: X('ab.FAIL', i)
    # ---- ua
    if k1 is not None:
        i = x - 1; V = vOpt(par1(i)); w = Y.add(V, ONE)
        for W in invd.decomps(V, C.v(k1)):
            cnt['ua.cases'] += 1; cnt['ua.cases.' + cls] += 1
            if not [r for r in summ(V) if lt(r, W)]: cnt['ua.vacuous'] += 1; continue
            if strong(V, W): cnt['ua.strong'] += 1; continue
            if D.CS(w): cnt['ua.weak.CS'] += 1; continue
            if pv2.WCS2(vOpt(par0(i)), w): cnt['ua.weak.WCS2'] += 1; continue
            X('ua.FAIL', (i, k1, Y.tstr(W)))
    return cnt, ex

def work(b):
    cnt = collections.Counter(); ex = {}
    for M in b:
        try: c, e = probe(M)
        except Exception as er:
            c = collections.Counter({'exc.' + type(er).__name__: 1}); e = {'exc': (len(M), ms(M), repr(er)[:200])}
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0')); NP = int(os.environ.get('NP', '2'))
    sets = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names == ['ALLSMALL']: sel = [f for f in sets if os.path.getsize(f) < 100e6]
    else: sel = [f for f in sets if f.split('/')[-1] in names or f.split('/')[-1][:-4] in names]
    tot = collections.Counter(); exs = {}; t0 = time.time()
    with Pool(NP) as pool:
        for f in sel:
            data = pv2.load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            c1 = collections.Counter()
            for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
                c1.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            tot.update(c1)
            print('SET', f.split('/')[-1], len(data), round(time.time() - t0), json.dumps({k: v for k, v in sorted(c1.items()) if k.endswith('.cases') or 'FAIL' in k or k == 'n' or k.startswith('exc')}), flush=True)
    print('TOTAL')
    for k, v in sorted(tot.items()): print('%10d %s' % (v, k))
    for k, v in sorted(exs.items()): print('EX', k, v)
