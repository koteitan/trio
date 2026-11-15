"""drop-keeps-inv: the weak component condition from the term alone.
Small0(w): every component of w at the level 0 is at most Om_w.  Then WCS2 a w holds for every a (wcs2_of_small0 in
V3ADrTail.lean), so WCSP2 M rho i w holds.  How many instances of the residuals have it:
 ua    residual UpgAbsE (x-1 upgrades to k, W = bumpW(k) and V = v(P_1(x-1)) not below E0, V not a prefix of
       v(P_0(x-1))): Small0(V+1), by the old class (vacuous / strong / weak CS / weak WCS2);
 wcb   WeakCSBump (i < x bump-type, v'(i) not lhdE v(i), v'(i) not below E0): CS / Small0 / only WCS2;
 wcu   WeakCSUpg (i + 1 < x, row 2 of i zero, i upgrades to k, v'(k) not lhdE v(k), not CS(v'(k))): Small0(v'(k))."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, sumN
from lhd_exact import lhd, lhdE, comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms; summ = invd.summ; E0 = D.E0
def small0(w):
    W = (w, Z, Z)
    return all(le(g, W) for g in comps(Z, w))
def lsum(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out
def probe(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 3: return cnt, ex
    C = Ctx(M); T = Ctx(M[:-1]); x = len(M) - 1; n = len(M)
    if not (C.ok and T.ok): return cnt, ex
    def X(tag, info=''):
        cnt[tag] += 1
        if tag not in ex or len(M) < ex[tag][0]: ex[tag] = (len(M), ms(M), str(info)[:300])
    par0 = lambda i: C.e.par(0, i); par1 = lambda i: C.e.par(1, i)
    vOpt = lambda p: C.v(p) if p is not None else Z
    # ua: the residual UpgAbsE
    k = C.upg(x - 1)
    if k is not None:
        i = x - 1; V = vOpt(par1(i)); W = C.bumpW(k); w = Y.add(V, ONE)
        lV, l0 = lsum(V), lsum(vOpt(par0(i)))
        if not lt(W, E0) and not lt(V, E0) and l0[:len(lV)] != lV:
            low = [r for r in summ(V) if lt(r, W)]
            if not low: kind = 'vacuous'
            elif all(lhd(r, W) for r in low): kind = 'strong'
            elif D.CS(w): kind = 'weak CS'
            elif pv2.WCS2(vOpt(par0(i)), w): kind = 'weak WCS2'
            else: kind = 'FAIL'
            X('ua residual, Small0(V+1):%d, %s' % (small0(w), kind), (i, k, Y.tstr(w)))
    # wcb
    for i in range(x):
        if lhdE(T.v(i), C.v(i)) or not C.e12(i): continue
        w = T.v(i)
        if lt(w, E0): continue
        X('wcb %s' % ('CS' if D.CS(w) else ('Small0' if small0(w) else ('only WCS2' if pv2.WCS2(vOpt(par0(i)), w) else 'FAIL'))), (i, Y.tstr(w)))
    # wcu
    for i in range(x - 1):
        if M[i][1] == 0 or M[i][2] != 0: continue
        k = C.upg(i)
        if k is None: continue
        w = T.v(k)
        if lhdE(w, C.v(k)) or D.CS(w): continue
        X('wcu Small0:%d' % small0(w), (i, k, Y.tstr(w)))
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
    CAP = int(os.environ.get('CAP', '0')); NP = int(os.environ.get('NP', '1'))
    sets = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names == ['ALLSMALL']: sel = [f for f in sets if os.path.getsize(f) < 100e6]
    else: sel = [f for f in sets if f.split('/')[-1][:-4] in names]
    tot = collections.Counter(); exs = {}
    with Pool(NP) as pool:
        for f in sel:
            data = pv2.load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print('SET', f.split('/')[-1], json.dumps(dict(sorted(tot.items()))), flush=True)
    for k, v in sorted(tot.items()): print('%10d %s' % (v, k))
    for k, v in sorted(exs.items()): print('EX', k, v)
