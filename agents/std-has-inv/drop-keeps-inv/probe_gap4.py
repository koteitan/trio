"""drop-keeps-inv/hard-gap: the nested class of the open components of HardGapI.
Open component g (as in probe_gap3.py, after hard_main and hard_prefix): it lies in the argument b' of the first
top-level summand psi e' b' of y' that differs from the summand psi e b of y at the same place (P the common prefix).
Classes:
 - e' = e or not;
 - g = P + psi e beta + gamma with b' < beta <= b and beta a component of b' at the level a (the reduction on paper);
 - where beta sits in b', walking b' and b together (P1 the common prefix, psi e1' b1' / psi e1 b1 the first differing
   summands): in P1 / in the subscript e1' (and e1' lhdE e1 or not) / in the argument b1' / after it / other;
 - the number of levels until the summands differ in the subscript or one list ends."""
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
def first_diff(t1, t0):
    l1, l0 = summ(t1), summ(t0); K = 0
    while K < len(l1) and K < len(l0) and l1[K] == l0[K]: K += 1
    return l1, l0, K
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
        # NBfree: the first differing top-level summands psi e b1 (new), psi e b0 (old) with the same subscript e > s:
        # no component of b1 at the level a lies in (b1, b0]
        q1, q0, KK = first_diff(y1, y)
        if KK < len(q1) and KK < len(q0) and q1[KK][0] == q0[KK][0] and lt(s, q1[KK][0]):
            bb1, bb0 = q1[KK][1], q0[KK][1]
            cnt['NBfree.cases'] += 1
            nb = [g for g in comps(vi, bb1) if lt(bb1, g) and le(g, bb0)]
            if nb: X('NBfree.FAIL', (i, cs, Y.tstr(nb[0])))
            if any(lt(bb1, g) for g in comps(vi, bb1)): cnt['NBfree: a component of b1 above b1 exists (it is above b0)' if not nb else 'NBfree.fail'] += 1
        G = comps(vi, y1); Gs = set(comps(s, y1)); old = (s, y, Z)
        gap = set(g for g in G if g not in Gs and lt(old, g) and lt(B, g) and g and lt(s, g[0]))
        if not gap: continue
        l1, l0, K = first_diff(y1, y)
        covered = set()
        for k in range(min(K + 1, len(l1), len(l0))):
            if lt(s, l1[k][0]) and lhdE(l1[k][0], l0[k][0]): covered.update(comps(vi, l1[k][0]))
        for k in range(min(K, len(l0) - 1) + 1):
            if k < len(l0) and lt(s, l0[k][0]): covered.update(comps(vi, mk(l1[:k])))
        rest = [g for g in gap if g not in covered]
        if not rest: continue
        cnt['instances with an open comp'] += 1
        if K >= len(l1) or K >= len(l0): X('the list of y1 or of y ends at the first difference', (i, cs)); continue
        e1, b1 = l1[K][0], l1[K][1]; e0, b0 = l0[K][0], l0[K][1]
        # depth until the subscripts differ
        dep = 0; t1, t0 = y1, y
        while True:
            m1, m0, k = first_diff(t1, t0)
            if k >= len(m1) or k >= len(m0): end = 'a list ends'; break
            if m1[k][0] != m0[k][0]: end = 'subscripts differ'; break
            t1, t0 = m1[k][1], m0[k][1]; dep += 1
            if dep > 6: end = 'deep'; break
        cnt['walk: %s at depth %d' % (end, min(dep, 4))] += 1
        P = mk(l1[:K]); lp = summ(P)
        for g in rest:
            cnt['open comps'] += 1
            same = e1 == e0
            lg = summ(g)
            red = None
            if lg[:len(lp)] == lp and len(lg) > len(lp) and lg[len(lp)][0] == e1:
                beta = lg[len(lp)][1]
                if lt(b1, beta) and le(beta, b0) and beta in comps(vi, b1): red = beta
            if red is None:
                X('open comp: e1=e0:%d, no reduction to a component of b1 in (b1, b0]' % same, (i, cs, Y.tstr(g))); continue
            n1, n0, k1 = first_diff(b1, b0)
            where = 'other'
            if red in comps(vi, mk(n1[:k1])): where = 'in the nested common prefix'
            elif k1 < len(n1) and k1 < len(n0):
                f1, f0 = n1[k1], n0[k1]
                if red in comps(vi, f1[0]): where = 'in the nested subscript, lhdE:%d' % lhdE(f1[0], f0[0])
                elif red == f1[1] or red in comps(vi, f1[1]): where = 'in the nested argument (same subscript:%d)' % (f1[0] == f0[0])
                elif red in comps(vi, mk(n1[k1 + 1:])): where = 'after the nested differing summand'
            elif k1 < len(n1) and red in comps(vi, mk(n1[k1:])): where = 'in the nested tail (old list ended)'
            X('open comp: e1=e0:%d, reduced beta %s' % (same, where), (i, cs, Y.tstr(g)))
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
