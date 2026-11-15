"""drop-keeps-inv/bump-abs: classes of the instances of BumpAbsCB2 (sigma' = the values of M.take x).
Instance: i with rows 1, 2 nonzero, the collapse guard, a guard (StrongG / the parent of x is not a bump child / v(x) = 0),
and a summand r of v(P_1 i) with r < W and not r < W' (W, W' the bump terms of i in M and in M.take x).
Classes: which guards hold (S = StrongG, P = XParNB, Z = v(x) = 0); strong (all such r are lhd W) or the weak route;
v'(i) lhdE v(i) or not; x a child of i / of a bump child of i / deeper below a bump child of i."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, isOT, sumN
from lhd_exact import lhd, lhdE, comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms; summ = invd.summ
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
    bump = lambda i: (M[i][0] + 1, M[i][1], 1)
    p0x = par0(x); xparnb = True
    if p0x is not None:
        g = par0(p0x)
        if g is not None and M[p0x] == bump(g): xparnb = False
    vx0 = (C.v(x) == Z)
    for i in range(x):
        if not C.e12(i): continue
        bj = [j for j in C.ch(i) if M[j] == bump(i)]
        if not all(C.ch(j) != [x] or vx0 for j in bj): continue
        sg = True
        for jl in T.ch(i):
            if M[jl] != bump(i): continue
            if not D.BRelS(D.sumN([T.o(k) for k in T.ch(jl)]), D.sumN([C.o(k) for k in C.ch(jl)])): sg = False; break
        if not (sg or xparnb or vx0): continue
        W = C.bumpW(i); W1 = T.bumpW(i)
        rs = [r for r in summ(vOpt(par1(i))) if not lt(r, W1) and lt(r, W)]
        if not rs: continue
        strong = all(lhd(r, W) for r in rs)
        def bt(Cx, d): return Y.omega(sumN([Cx.o(k) for k in Cx.ch(d)])) if M[d] == bump(i) else Z
        if x in C.ch(i) and M[x] == bump(i):
            same = all(bt(T, d) == bt(C, d) for d in T.ch(i))
            pos = 'x leaf bump child of i, earlier bump terms %s' % ('unchanged' if same else 'changed')
        elif x in C.ch(i): pos = 'x child of i, not a bump child'
        elif any(x in C.ch(j) for j in bj): pos = 'x child of a bump child'
        elif any(invd.anc0(C, j, x) for j in bj): pos = 'x below a bump child'
        else: pos = 'x elsewhere'
        X('ab guards=%s%s%s %s v1(i) lhdE v(i):%d %s' % ('S' if sg else '-', 'P' if xparnb else '-', 'Z' if vx0 else '-',
          'strong' if strong else 'weak', lhdE(T.v(i), C.v(i)), pos), i)
        cnt['ab.cases'] += 1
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
