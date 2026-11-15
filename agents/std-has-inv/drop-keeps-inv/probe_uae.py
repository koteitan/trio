"""drop-keeps-inv/upg-abs: classes of the instances of the residual UpgAbsE.
x-1 upgrades to k, V = v(P_1(x-1)), W = bumpW(k), neither below epsilon_0; p = P_0(x-1).
Classes: V is a prefix (as a list of summands) of v(p) (then WCS2 (v p) (V+1) holds: the components of V are
components of v(p)); the alternative that holds (vacuous / strong / weak CS / weak WCS2); k = p."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le
from lhd_exact import lhd, comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms; summ = invd.summ; E0 = D.E0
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
    W = C.bumpW(k)
    if lt(W, E0) or lt(V, E0): return cnt, ex
    low = [r for r in summ(V) if lt(r, W)]; w = Y.add(V, ONE)
    if not low: kind = 'vacuous'
    elif all(lhd(r, W) for r in low): kind = 'strong'
    elif D.CS(w): kind = 'weak CS'
    elif pv2.WCS2(a, w): kind = 'weak WCS2'
    else: kind = 'FAIL'
    sv, sa = summ(V), summ(a)
    pre = sa[:len(sv)] == sv
    X('uaE %-9s V prefix of v(P0):%d k=P0:%d side:%d' % (kind, pre, k == p0, D.CS(w) or pv2.WCS2(a, w)), (i, k))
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
