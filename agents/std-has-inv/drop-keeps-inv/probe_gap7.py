"""drop-keeps-inv/hard-gap: where the first differing top-level summands of y' and y come from.
Hard instance (i, cs) as in probe_gap3.py.  y' = the state of cs in M.take x, y = the state of cs in M.
c1 = the last counted child of cs in M.take x, Bc = the state of cs before c1 (in M.take x), o1' = o'(c1), o1 = o(c1).
Tags: whether x is a counted child of cs in M; whether the counted children of cs before c1 and the state before c1 agree
in M and M.take x; whether o1' = o1; whether c1 rewrites the state of cs (new / old); and the origin of the first
differing summands X1 (of y') and X0 (of y): 'X1 = o1'' / 'X0 = o1' (the child was appended), or not.
Also, when both rewrite and x is not a child of cs: the subscripts of o1', o1 agree or not.
'place ...': the same tags for the instances that have a place not covered by hard_prefix, hard_first (probe_gap6.py)."""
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
        clT = [d for d in T.ch(cs) if T.counted(cs, d)]
        clC = [d for d in C.ch(cs) if C.counted(cs, d)]
        if not clT: X('cs has no counted child in M.take x', (i, cs)); continue
        c1 = clT[-1]
        xch = 'x child of cs:%d' % (clC == clT + [x])
        if clC != clT and clC != clT + [x]: X('counted children of cs differ otherwise', (i, cs)); continue
        BcT = spa(s, sumN([T.o(d) for d in clT[:-1]])); BcC = spa(s, sumN([C.o(d) for d in clT[:-1]]))
        if BcT != BcC: X('the state before c1 differs', (i, cs)); continue
        o1n, o1o = T.o(c1), C.o(c1)
        if not (o1n and o1o and o1n[2] == Z and o1o[2] == Z): X('o(c1) is not one summand', (i, cs)); continue
        def tr(o): return lt(BcT, o[1]) and lt(Om(s), o)
        tn, to = tr(o1n), tr(o1o)
        l1, l0 = summ(y1), summ(y); K = 0
        while K < len(l1) and K < len(l0) and l1[K] == l0[K]: K += 1
        X1 = l1[K] if K < len(l1) else None; X0 = l0[K] if K < len(l0) else None
        org = 'X1=o1n:%d X0=o1o:%d' % (X1 == o1n, X0 == o1o)
        tag = '%s, o1 same:%d, rewrites new:%d old:%d, %s' % (xch, o1n == o1o, tn, to, org)
        X(tag, (i, cs))
        # the places that hard_prefix, hard_first do not cover (as in probe_gap6.py)
        if X1 is not None:
            if not lt(s, X1[0]): X('place X1/low: ' + tag, (i, cs))
            elif not lhdE(X1, X0): X('place X1/other: ' + tag, (i, cs))
            if l1[K + 1:]: X('place after: ' + tag, (i, cs))
        if tn and to and clC == clT:
            cnt['both rewrite, x not a child: subscripts of o1 equal:%d, lhdE(o1n, o1o):%d' % (o1n[0] == o1o[0], lhdE(o1n, o1o))] += 1
            if o1n[0] == o1o[0]:
                t = o1n[0]
                cnt['both rewrite, same subscript: hi equal:%d' % (D.hi(t, o1n[1]) == D.hi(t, o1o[1]))] += 1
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
