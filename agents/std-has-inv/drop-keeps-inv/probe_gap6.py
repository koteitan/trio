"""drop-keeps-inv/hard-gap: why the places of y' that the Lean lemmas do not cover have no component in the gap.
Hard instance (i, cs) as in probe_gap3.py; K, X1 = psi e1 b1, X0 as in probe_gap5.py.
Places not covered by hard_prefix, hard_first:
 'X1/other': the summand X1 when e1 > s and X1 is not lhdE X0;   'X1/low': the summand X1 when e1 <= s;
 'after': the summands of y' after K.
For every component g of the place at the level a, the first reason in this order:
 'at most y1' (nothing to prove), 'component at the level s', 'at most B', 'at most psi_s(y)', 'head subscript at most s',
 'in a subscript e1 lhdE e0' (hard_main), 'GAP' (a component with the premises of the lemma).
Also: how many instances have each place, and whether the place has a component above y1 at all."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, spa, sumN, split, succ
from lhd_exact import comps, lhdE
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
        l1, l0 = summ(y1), summ(y); K = 0
        while K < len(l1) and K < len(l0) and l1[K] == l0[K]: K += 1
        places = []
        if K < len(l1):
            X1, X0 = l1[K], l0[K]
            if not lt(s, X1[0]): places.append(('X1/low', comps(vi, X1), None))
            elif not lhdE(X1, X0):
                places.append(('X1/other', comps(vi, X1), set(comps(vi, X1[0])) if lhdE(X1[0], X0[0]) else None))
            if l1[K + 1:]: places.append(('after', comps(vi, mk(l1[K + 1:])), None))
        Gs = set(comps(s, y1)); old = (s, y, Z)
        for name, cs_, sub in places:
            cnt['place %s: instances' % name] += 1
            if any(lt(y1, g) for g in cs_): X('place %s: instances with a component above y1' % name, (i, cs))
            for g in set(cs_):
                if le(g, y1): r = 'at most y1'
                elif g in Gs: r = 'component at the level s'
                elif le(g, B): r = 'at most B'
                elif le(g, old): r = 'at most psi_s(y)'
                elif not lt(s, g[0]): r = 'head subscript at most s'
                elif sub is not None and g in sub: r = 'in a subscript e1 lhdE e0'
                else: r = 'GAP'
                X('place %s: %s' % (name, r), (i, cs, Y.tstr(g)))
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
