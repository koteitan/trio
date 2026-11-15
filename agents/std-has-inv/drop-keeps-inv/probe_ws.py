"""drop-keeps-inv: the residual HBumpWeakSrc (V3ADrDrop.lean) in its present form, with classes.
 shape    BumpWeakShapeSrcB: i bump-type, j bump child of i, k child of j, o(k) = psi w y (w != 0), weak source
          (k < x, o'(k) != o(k), v'(k) not lhdE v(k)), x a counted child of i  ->  UpgBad(x-1) and BadPos.
          Classes: k = x-1 or k < x-1; k has a counted child in M or not.
 wcb      WeakCSBump: i < x bump-type, v'(i) not lhdE v(i)  ->  CS(v'(i)) or WCS2(v(P0 i), v'(i)).
 wcu      WeakCSUpg: i+1 < x, row 2 of i zero, i upgrades to k, v'(k) not lhdE v(k), not CS(v'(k))
          ->  WCS2(v(P0 i), v'(k)).
 Also: the instances of WeakCS2 that are no longer needed (i = x-1 with row 2 zero; upgrade sources with CS)."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le
from lhd_exact import lhd, lhdE, comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms; summ = invd.summ
def probe(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 3: return cnt, ex
    C = Ctx(M); T = Ctx(M[:-1]); x = len(M) - 1; n = len(M)
    if not (C.ok and T.ok): return cnt, ex
    cnt['n'] += 1
    def X(tag, info=''):
        cnt[tag] += 1
        if tag not in ex or len(M) < ex[tag][0]: ex[tag] = (len(M), ms(M), str(info)[:300])
    par0 = lambda i: C.e.par(0, i); par1 = lambda i: C.e.par(1, i)
    vOpt = lambda p: C.v(p) if p is not None else Z
    bump = lambda i: (M[i][0] + 1, M[i][1], 1)
    def strong(V, W): return all(not lt(r, W) or lhd(r, W) for r in summ(V))
    k1 = C.upg(x - 1)
    UB = k1 is not None and any(not strong(vOpt(par1(x - 1)), W) for W in invd.decomps(vOpt(par1(x - 1)), C.v(k1)))
    p1 = par0(x - 1); g1 = par0(p1) if p1 is not None else None
    badpos = g1 is not None and M[p1] == bump(g1) and invd.anc0(C, g1, x)
    weak = [i for i in range(x) if not lhdE(T.v(i), C.v(i))]
    # shape
    for i in range(n):
        if not C.e12(i): continue
        if not (x in C.ch(i) and C.counted(i, x)): continue
        for j in C.ch(i):
            if M[j] != bump(i): continue
            for k in C.ch(j):
                o = C.o(k)
                if not (o and o[0] != Z and o[2] == Z): continue
                if k < x and T.o(k) != o and k in weak:
                    cc = [c for c in C.ch(k) if C.counted(k, c)]
                    X('shape k=x-1:%d counted child of k:%d ok:%d' % (k == x - 1, bool(cc), UB and badpos), (i, j, k))
    # component condition
    for i in weak:
        w = T.v(i); a = vOpt(par0(i)); cs = D.CS(w); ok = cs or pv2.WCS2(a, w)
        if C.e12(i):
            X('wcb %s' % ('CS' if cs else ('WCS2' if ok else 'FAIL')), i)
        elif i == x - 1: cnt['WeakCS2 at x-1 with row 2 zero (not needed): %s' % ('CS' if cs else ('WCS2' if ok else 'FAIL'))] += 1
        else:
            k = C.upg(i)
            if k is not None and i + 1 < x and k in weak:
                if cs: cnt['WeakCS2 at an upgrade source with CS (not needed)'] += 1
                else: X('wcu %s' % ('WCS2' if ok else 'FAIL'), (i, k))
            else: X('WeakCS2 other: %s' % ('CS' if cs else ('WCS2' if ok else 'FAIL')), i)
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
