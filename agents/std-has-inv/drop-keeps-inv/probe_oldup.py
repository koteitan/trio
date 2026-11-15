"""drop-keeps-inv/hard-gap: the statement OldUp about the old values (M alone, in the drop situation).
Hard instance (i, cs): a = v(i) < s, o'(cs) = psi s y', o(cs) = psi s y, both trigger, hi(y') < hi(y); B = state before cs.
c1 = the last counted child of cs in M.take x.
 OldUp       v'(c1) != v(c1)  ->  every d in comps a (v c1) is <= Om(v c1) or <= B.
 OldUpAll    the same without the premise v'(c1) != v(c1).
 OldUpKids   the same for every counted child c of cs in M (a statement about M alone, for a rewriting frame (i, cs)).
Also: in the case v'(c1) != v(c1): y' = B_cs + Om(v' c1) (B_cs = state of cs before c1)?  v'(c1) lhdE v(c1)?"""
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
        def small(c): return all(le(d, Om(C.v(c))) or le(d, B) for d in comps(vi, C.v(c)))
        for c in C.CL(cs):
            cnt['OldUpKids.cases'] += 1
            if not small(c): X('OldUpKids.FAIL', (i, cs, c))
        clc = [d for d in T.ch(cs) if T.counted(cs, d)]
        if not clc: cnt['no counted child of cs in M.take x'] += 1; continue
        c1 = clc[-1]
        cnt['OldUpAll.cases'] += 1
        if not small(c1): X('OldUpAll.FAIL', (i, cs, c1))
        if T.v(c1) == C.v(c1): cnt['v(c1) unchanged'] += 1; continue
        cnt['OldUp.cases'] += 1
        if not small(c1): X('OldUp.FAIL', (i, cs, c1))
        Bcs = spa(s, sumN([C.o(d) for d in clc[:-1]]))
        if y1 != Y.add(Bcs, Om(T.v(c1))): X('y1 is not B_cs + Om(v1 c1)', (i, cs, c1))
        if not lhdE(T.v(c1), C.v(c1)): cnt['OldUp: v1(c1) weak'] += 1
        if not all(le(d, Om(T.v(c1))) or le(d, B) for d in comps(vi, T.v(c1))): X('new subscript not small-or-B', (i, cs, c1))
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
