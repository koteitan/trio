"""drop-keeps-inv/hard-gap: the relation of the first differing top-level summands of y' and y in a hard instance.
Hard instance (i, cs) as in probe_gap3.py.  K = the first place where the lists of top-level summands of y' and y differ,
X1 = psi e1 b1 the summand of y' at K (if any), X0 = psi e0 b0 the summand of y at K.
Counts:
 - 'first: ...': y' ends at K / e1 <= s / e1 > s and X1 lhdE X0 (as terms with one summand) / e1 > s and not;
 - the same for the arguments (b1 lhdE b0) when e1 = e0, and for the instances where a component of b1 at the level a
   lies in (b1, b0] ('NB');
 - the components of the gap (as in probe_gap3.py, before the exclusions) that remain after hard_prefix and hard_first
   (hard_first: a component of X1 at the level a, when s < e1 and X1 lhdE X0), and where they sit."""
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
        first = False
        if K >= len(l1): cnt["first: y' ends at K"] += 1
        else:
            X1, X0 = l1[K], l0[K]
            if not lt(s, X1[0]): X("first: e1 <= s", (i, cs))
            else:
                first = lhdE(X1, X0)
                if first: cnt['first: e1 > s, X1 lhdE X0'] += 1
                else: X('first: e1 > s, X1 NOT lhdE X0', (i, cs, Y.tstr(X1), Y.tstr(X0)))
                if X1[0] == X0[0]:
                    b1, b0 = X1[1], X0[1]
                    cnt['same subscript'] += 1
                    cnt['same subscript: b1 lhdE b0: %d' % lhdE(b1, b0)] += 1
                    if any(lt(b1, g) and le(g, b0) for g in comps(vi, b1)):
                        X('NB: X1 lhdE X0: %d, b1 lhdE b0: %d' % (first, lhdE(b1, b0)), (i, cs))
                else:
                    cnt['other subscript: e1 lhdE e0: %d, X1 lhdE X0: %d' % (lhdE(X1[0], X0[0]), first)] += 1
        G = comps(vi, y1); Gs = set(comps(s, y1)); old = (s, y, Z)
        gap = set(g for g in G if g not in Gs and lt(old, g) and lt(B, g) and g and lt(s, g[0]))
        if not gap: continue
        cnt['hard.with_gap'] += 1
        covered = set(comps(vi, mk(l1[:K])))
        n1 = len([g for g in gap if g not in covered])
        cnt['gap comps'] += len(gap); cnt['gap comps removed by hard_prefix'] += len(gap) - n1
        if first: covered.update(comps(vi, l1[K]))
        rest = [g for g in gap if g not in covered]
        cnt['gap comps removed by hard_first'] += n1 - len(rest)
        if not rest: continue
        X('hard.with_gap after hard_prefix, hard_first', (i, cs))
        for g in rest:
            where = 'other'
            if K < len(l1) and g in comps(vi, l1[K]): where = 'in X1 (not lhdE or e1 <= s)'
            elif g in comps(vi, mk(l1[K + 1:])): where = 'after K'
            X('rest: ' + where, (i, cs, Y.tstr(g)))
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
