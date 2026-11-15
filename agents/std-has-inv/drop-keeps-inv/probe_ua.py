"""drop-keeps-inv: classes of the instances of the field ua (canonical W = bumpW(k)).
i = x - 1 upgrades to k; V = v(P_1 i), W = bumpW(k) (the only W with v(k) = V + W).
Classes: k = x or an ancestor; P_0(i) = P_1(i); no summand of V below W (vacuous) / all such summands lhd W (strong) /
weak by CS(V+1) / weak by WCS2(v(P_0 i), V+1) / FAIL."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le
from lhd_exact import lhd, comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms; summ = invd.summ
def probe(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 3: return cnt, ex
    C = Ctx(M); x = len(M) - 1
    if not C.ok: return cnt, ex
    i = x - 1; k = C.upg(i)
    if k is None: return cnt, ex
    def X(tag, info=''):
        cnt[tag] += 1
        if tag not in ex or len(M) < ex[tag][0]: ex[tag] = (len(M), ms(M), str(info)[:300])
    p0 = C.e.par(0, i); p1 = C.e.par(1, i)
    V = C.v(p1) if p1 is not None else Z; a = C.v(p0) if p0 is not None else Z
    Ws = list(invd.decomps(V, C.v(k)))
    cnt['ua.decomps=%d' % len(Ws)] += 1
    W = C.bumpW(k)
    if Ws != [W]: X('ua.decomp_not_canonical', (i, k))
    low = [r for r in summ(V) if lt(r, W)]
    w = Y.add(V, ONE)
    if not low: kind = 'vacuous'
    elif all(lhd(r, W) for r in low): kind = 'strong'
    elif D.CS(w): kind = 'weakCS'
    elif pv2.WCS2(a, w): kind = 'weakWCS2'
    else: kind = 'FAIL'
    side = D.CS(w) or pv2.WCS2(a, w)
    t = 2 if M[x][2] else (1 if M[x][1] else 0)
    X('ua k=%s P0=P1:%d %-8s side=%d' % ('x' if k == x else 'anc', p0 == p1, kind, side), (i, k))
    cnt['ua.cases'] += 1; cnt['ua.' + kind] += 1; cnt['ua.t%d' % t] += 1
    if side: cnt['ua.side_holds'] += 1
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
    for k, v in sorted(tot.items()): print('%10d %s' % (v, k))
    for k, v in sorted(exs.items()): print('EX', k, v)
