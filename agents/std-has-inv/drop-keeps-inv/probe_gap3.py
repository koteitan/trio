"""drop-keeps-inv/hard-gap: the instances of the residual HardGapI (V3ADrDrop.lean) in its present form.
Hard instance (i, cs): a = v(i) < s, o'(cs) = psi s y', o(cs) = psi s y, both trigger, hi(y') < hi(y); B = state before cs.
Open component g: g in comps a y', g not in comps s y', psi s y < g, B < g, s < lev g, and g is not a component (level a)
of a top-level subscript e' of y' with  y' = P + psi e' b' + R', y = P + psi e b + R, s < e', e' lhdE e (hard_main),
and g is not a component of a common prefix P with y' = P + X', y = P + psi e b + R, s < e (hard_prefix),
and g is not (the argument b' or a component of b') for y' = P + psi e b' + R', y = P + psi e b + R, s < e, where no
component of b' at the level a lies in (b', b] (hard_arg).
Counts: hard instances; instances with an open component; open components; where they sit:
 'arg': in the argument of the first differing top-level summand of y';  'prefix arg': in the argument of a summand of the
 common prefix;  'tail': in a summand of y' after the first differing one;  'sub not lhdE': in the subscript of the first
 differing summand, which is not lhdE the old one;  'other'."""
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
        G = comps(vi, y1); Gs = set(comps(s, y1)); old = (s, y, Z)
        gap = set(g for g in G if g not in Gs and lt(old, g) and lt(B, g) and g and lt(s, g[0]))
        if not gap: continue
        l1, l0 = summ(y1), summ(y); K = 0
        while K < len(l1) and K < len(l0) and l1[K] == l0[K]: K += 1
        covered = set()
        for k in range(min(K + 1, len(l1), len(l0))):
            e1, e0 = l1[k][0], l0[k][0]
            if lt(s, e1) and lhdE(e1, e0): covered.update(comps(vi, e1))
        n1 = len([g for g in gap if g not in covered])
        cnt['open comps removed by hard_main'] += len(gap) - n1
        # hard_prefix: components of a common prefix P with y = P + psi e b + R, s < e
        for k in range(min(K, len(l0) - 1) + 1):
            if k < len(l0) and lt(s, l0[k][0]):
                P = Z
                for q in reversed(l1[:k]): P = (q[0], q[1], P)
                covered.update(comps(vi, P))
        n2 = len([g for g in gap if g not in covered])
        cnt['open comps removed by hard_prefix'] += n1 - n2
        # hard_arg: the argument of a summand with the same subscript e > s at the same place, if no component of the
        # new argument lies above it and at most at the old argument
        nbfail = False
        for k in range(min(K + 1, len(l1), len(l0))):
            if l1[k][0] == l0[k][0] and lt(s, l1[k][0]):
                b1, b0 = l1[k][1], l0[k][1]; cb = comps(vi, b1)
                if any(lt(b1, g) and le(g, b0) for g in cb): nbfail = True
                else: covered.add(b1); covered.update(cb)
        rest = [g for g in gap if g not in covered]
        cnt['open comps removed by hard_arg'] += n2 - len(rest)
        if not rest: cnt['hard.all open comps removed by hard_main, hard_prefix, hard_arg'] += 1; continue
        if nbfail: cnt['hard.with_open_gap: a component of the new argument in (b1, b0]'] += 1
        X('hard.with_open_gap', (i, cs))
        for g in rest:
            cnt['open comps'] += 1
            where = 'other'
            if K < len(l1):
                d1 = l1[K]
                if g == d1[1] or g in comps(vi, d1[1]): where = 'arg of the first differing summand'
                elif g in comps(vi, d1[0]): where = 'subscript of the first differing summand (not lhdE or not above s)'
            if where == 'other':
                if any(g == q[1] or g in comps(vi, q[1]) for q in l1[:K]): where = 'arg of a summand of the common prefix'
                elif any(g in comps(vi, q) for q in l1[K + 1:]): where = 'summand after the first differing one'
            X('open comp: ' + where, (i, cs, Y.tstr(g)))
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
