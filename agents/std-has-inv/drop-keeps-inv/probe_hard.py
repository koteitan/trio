"""drop-keeps-inv: classes of the instances of HardArg (field hard).
Instance: i < x, cs = last counted child of i in M.take x, o'(cs) = psi s y', o(cs) = psi s y, v(i) < s, both trigger,
hi(y') < hi(y)  (hi = the part of the argument >= Om(s+1)).  a = v(i), B = state before cs.
Classes: depth of x below cs; hi' prefix of hi; lo' = 0; where the components g of y' at level a lie:
 g <= y' / g <= hi' / g < hi' + Om(s+1) / only g <= H."""
import sys, json, collections, os, random, time
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, isOT, spa, sumN, split, succ, app
from lhd_exact import lhd, lhdE, comps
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
        h1, l1 = split(y1, Om(succ(s))); h0, l0 = split(y, Om(succ(s)))
        # depth of x below cs
        d = 0; q = C.e.par(0, x)
        while q is not None and q != cs: q = C.e.par(0, q); d += 1
        dep = 'd%d' % min(d, 3) if q == cs else 'off'
        s1, s0 = summ(h1), summ(h0)
        pre = 'pre' if s0[:len(s1)] == s1 else 'dif'
        lo = 'lo=0' if l1 == Z else 'lo!=0'
        cv = comps(vi, y1); Hn = H(s, y1); up = app(h1, Om(succ(s)))
        if all(le(g, h1) for g in cv): kind = 'g<=hi1'
        elif all(le(g, y1) for g in cv): kind = 'g<=y1'
        elif all(lt(g, up) for g in cv): kind = 'g<hi1+Om'
        elif all(le(g, Hn) for g in cv): kind = 'g<=H'
        else: kind = 'FAIL'
        bst = 'B=0' if B == Z else 'B!=0'
        X('hard %s %s %s %s %s vi=0:%d' % (dep, pre, lo, kind, bst, vi == Z), (i, cs))
        cnt['hard.cases'] += 1; cnt['hard.kind.' + kind] += 1; cnt['hard.dep.' + dep] += 1; cnt['hard.' + pre] += 1
        cnt['hard.' + lo] += 1; cnt['hard.' + bst] += 1
        # old OT bound: every g < H(s, y); candidate: g in comps is dominated by a comp of y  (Lhd with c = old)
        co = comps(vi, y) + [y]
        if all(any(le(g, dd) for dd in co) for g in cv): cnt['hard.dom_by_old'] += 1
        # is the new high part a state of the old frame of cs?  (prefix states of CL M cs)
        clc = C.CL(cs); sts = [spa(s, sumN([C.o(dd) for dd in clc[:j]])) for j in range(len(clc) + 1)]
        if y1 in sts: cnt['hard.y1_is_old_state'] += 1
        if h1 in [split(t, Om(succ(s)))[0] for t in sts]: cnt['hard.hi1_is_hi_of_old_state'] += 1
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
    CAP = int(os.environ.get('CAP', '0')); NP = int(os.environ.get('NP', '2'))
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
    for k, v in sorted(tot.items()): print('%10d %s' % (v, k))
    for k, v in sorted(exs.items()): print('EX', k, v)
