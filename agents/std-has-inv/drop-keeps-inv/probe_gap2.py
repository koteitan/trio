"""drop-keeps-inv/hard-gap: where the open gap components sit.
Open gap component (HardGapI): g in comps a y', g not in comps s y', psi s y < g, B < g, s < lev g.
Walk y' and y together along the path where they differ:  at a level the two terms (as lists of summands) have a
common prefix P_d, then a summand psi e' b' / psi e b that differs.  If e' = e, go into the arguments (b', b).
If e' != e, stop (the subscripts differ).  If one list ends, stop.
Class of g: 'prefix d' = g is a component (level a) of the common prefix at depth d (d = 0: the top level);
'rest' = not in any of them.  For 'rest': whether g is a component of the last differing summand of y' (the new part)
or of what follows it, and how the path ended."""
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
def walk(t1, t0):
    """returns (list of common prefixes as terms, end kind, last differing summand of t1 or None, rest of t1 after it)"""
    pre = []; d = 0
    while True:
        l1, l0 = summ(t1), summ(t0); k = 0
        while k < len(l1) and k < len(l0) and l1[k] == l0[k]: k += 1
        pre.append(mk(l1[:k]))
        if k == len(l1): return pre, 'new ends (prefix of old)', None, Z, None, d
        if k == len(l0): return pre, 'old ends', l1[k], mk(l1[k + 1:]), None, d
        a1, a0 = l1[k], l0[k]
        if a1[0] != a0[0]: return pre, 'subscripts differ', a1, mk(l1[k + 1:]), a0, d
        rest = mk(l1[k + 1:])
        if rest != Z: return pre, 'same subscript, new has a tail', a1, rest, a0, d
        t1, t0 = a1[1], a0[1]; d += 1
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
        cnt['hard.with_open_gap'] += 1
        pre, end, last, rest, lastold, depth = walk(y1, y)
        cnt['path end: ' + end] += 1
        sets = [set(comps(vi, P)) for P in pre]
        for g in gap:
            cnt['open gap comps'] += 1
            ds = [d for d, S in enumerate(sets) if g in S]
            if ds: cnt['open comp in a common prefix, depth %d' % min(min(ds), 4)] += 1; continue
            where = 'elsewhere'
            if last is not None and g in comps(vi, last): where = 'in the last differing summand'
            elif g in comps(vi, rest): where = 'after the last differing summand'
            X('open comp not in a common prefix: %s; path end: %s' % (where, end), (i, cs, Y.tstr(g)))
            if end == 'subscripts differ' and where == 'in the last differing summand':
                e1 = last[0]; e0 = lastold[0]
                insub = g in comps(vi, e1)
                oldok = all(le(dd, Om(e0)) or le(dd, B) for dd in comps(vi, e0))
                newok = all(le(dd, Om(e1)) or le(dd, B) for dd in comps(vi, e1))
                X('main class: arg0=%d depth=%d g in comps a e\'=%d  old subscript small-or-B=%d  new subscript small-or-B=%d  e\' lhd e=%d' %
                  (last[1] == Z, min(depth, 3), insub, oldok, newok, lhdE(e1, e0)), (i, cs, Y.tstr(g)))
                clc = [dd for dd in T.ch(cs) if T.counted(cs, dd)]
                c1 = clc[-1] if clc else None
                direct = c1 is not None and T.v(c1) == e1 and C.v(c1) == e0 and T.v(c1) != C.v(c1)
                X('main class depth=%d: e\' = v\'(c1), e = v(c1) for the last counted child c1 of cs: %d' % (min(depth, 3), direct), (i, cs, c1))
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
