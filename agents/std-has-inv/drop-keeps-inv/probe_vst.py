"""drop-keeps-inv: classes of the instances of VSmallNew (field vst).
Instance: i < x, cs = last counted child of i in M.take x, v'(cs) != v(cs).
Reason of the change at cs (chgX_false_cases): supg (cs = x-1 loses its upgrade), snb (x is a bump child of cs),
vupg (cs upgrades to k and v(k) changes), vbump (a child of a bump child of cs changes), vpar (v(P_1 cs) changes).
For each class: comps (v i) (v' cs) empty / only zeros / all <= Om(v' cs) / needs B; relation of v'(cs) to v(i); P_1(cs) = i?"""
import sys, json, collections, os, random, time
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, isOT, spa, sumN
from lhd_exact import lhd, lhdE, comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms; Om = D.Om
def probe(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 2: return cnt, ex
    C = Ctx(M); T = Ctx(M[:-1]); x = len(M) - 1
    if not (C.ok and T.ok): return cnt, ex
    def X(tag, info=''):
        cnt[tag] += 1
        if tag not in ex or len(M) < ex[tag][0]: ex[tag] = (len(M), ms(M), str(info)[:300])
    bump = lambda i: (M[i][0] + 1, M[i][1], 1)
    for i in range(x):
        cl = [d for d in T.ch(i) if T.counted(i, d)]
        if not cl: continue
        cs = cl[-1]; Lc = cl[:-1]; vi = C.v(i)
        vc, vc1 = C.v(cs), T.v(cs)
        if vc1 == vc: continue
        B = spa(vi, sumN([C.o(d) for d in Lc]))
        m = C.e.par(1, cs); k = C.upg(cs)
        rs = []
        if cs == x - 1 and k is not None: rs.append('supg')
        if x in C.ch(cs) and M[x] == bump(cs): rs.append('snb')
        if m is not None and T.v(m) != C.v(m): rs.append('vpar')
        if k is not None and k < x and T.v(k) != C.v(k): rs.append('vupg')
        if M[cs][2] != 0 and any(M[j] == bump(cs) and any(kk < x and T.o(kk) != C.o(kk) for kk in C.ch(j)) for j in C.ch(cs)): rs.append('vbump')
        if M[cs][2] != 0 and any(M[j] == bump(cs) and x in C.ch(j) for j in C.ch(cs)): rs.append('vbumpx')
        r = '+'.join(rs) or 'none'
        cv = comps(vi, vc1)
        if not cv: kind = 'empty'
        elif all(g == Z for g in cv): kind = 'zeros'
        elif all(le(g, Om(vc1)) for g in cv): kind = 'leOm'
        elif all(le(g, Om(vc1)) or le(g, B) for g in cv): kind = 'needsB'
        else: kind = 'FAIL'
        rel = 'v1<=vi' if le(vc1, vi) else 'v1>vi'
        X('vst %-14s %-6s %s P1cs=i:%d vi=0:%d' % (r, kind, rel, m == i, vi == Z), (i, cs))
        cnt['vst.cases'] += 1; cnt['vst.kind.' + kind] += 1; cnt['vst.reason.' + r] += 1
        if lhdE(vc1, vc): cnt['vst.lhdE'] += 1
        else: cnt['vst.weak.' + r] += 1
        # candidate: the new v is dominated through the old one: every g in comps is <= Om(v'cs) or <= a comp of v(cs) that is <= B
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
