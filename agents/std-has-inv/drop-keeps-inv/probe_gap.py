"""drop-keeps-inv: the gap components of HardGapI (V3ADrDrop.lean).
Hard instance (i, cs): a = v(i) < s, o'(cs) = psi s y', o(cs) = psi s y, both trigger, hi(y') < hi(y).
Gap component: g in comps a y', g not in comps s y', psi s y < g, s < lev g  (then g <= H s y: hard_descent2).
P = the common prefix (as lists of summands) of the high parts hi(y'), hi(y);  hi(y') = P + N', hi(y) = P + N.
A gap component that is a component of P is below P (comps_lt_prefix); the others are components of the tail N' + lo(y').
Counts: instances, instances with a gap component, gap components in P / in the tail, and for the tail ones the bound."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, spa, sumN, split, succ
from lhd_exact import comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms; Om = D.Om; hi = D.hi; H = D.H
def summ(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out
def mk(l):
    t = Z
    for q in reversed(l): t = (q[0], q[1], t)
    return t
def probe(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 2: return cnt, ex
    C = Ctx(M); T = Ctx(M[:-1]); x = len(M) - 1
    if not (C.ok and T.ok): return cnt, ex
    def X(tag, info=''):
        cnt[tag] += 1
        if tag not in ex or len(M) < ex[tag][0]: ex[tag] = (len(M), ms(M), str(info)[:300])
    for i in range(x):
        cl = [d for d in T.ch(i) if T.counted(i, d)]
        if not cl: continue
        cs = cl[-1]; Lc = cl[:-1]; vi = C.v(i)
        oc, oc1 = C.o(cs), T.o(cs)
        if not (oc and oc1 and oc[2] == Z and oc1[2] == Z and oc[0] == oc1[0]): continue
        B = spa(vi, sumN([C.o(d) for d in Lc]))
        s, y, y1 = oc[0], oc[1], oc1[1]
        def trig(yy): return lt(B, yy) and lt(Om(vi), (s, yy, Z))
        if not (lt(vi, s) and trig(y1) and trig(y) and lt(hi(s, y1), hi(s, y))): continue
        cnt['hard.cases'] += 1
        G = comps(vi, y1); Gs = set(comps(s, y1)); old = (s, y, Z); Hn = H(s, y1); Ho = H(s, y)
        gap = set(g for g in G if g not in Gs and lt(old, g) and g and lt(s, g[0]))
        if not gap: continue
        X('hard.with_gap', (i, cs))
        h1, h0 = summ(hi(s, y1)), summ(hi(s, y))
        k = 0
        while k < len(h1) and k < len(h0) and h1[k] == h0[k]: k += 1
        P = mk(h1[:k]); GP = set(comps(vi, P))
        for g in gap:
            cnt['gap comps'] += 1
            if not le(g, Ho): X('gap comp above H s y (contradicts hard_descent2)', (i, cs))
            if g in GP: cnt['gap comp in P'] += 1; continue
            kind = 'le_B' if le(g, B) else ('le_P' if le(g, P) else ('le_hi1' if le(g, mk(h1)) else ('le_H' if le(g, Hn) else 'FAIL')))
            X('gap comp in the tail: ' + kind, (i, cs, Y.tstr(g)))
            if g in comps(vi, y): cnt['gap comp in the tail: also a comp of y'] += 1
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
