"""drop-keeps-inv/bump-weak-src: classes of the instances of WeakCSUpg.
i + 1 < x, row 2 of i zero, i upgrades to k, v'(k) not lhdE v(k), not CS(v'(k)).
Classes: k = i + 1 or an ancestor; P_0(i) = P_0(k); WCS2(v(P_0 k), v'(k)) (known from PV2 at k);
v(P_0 i) vs v(P_0 k); P_0(k) = P_1(i)."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le
from lhd_exact import lhdE, comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms
def probe(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 3: return cnt, ex
    C = Ctx(M); T = Ctx(M[:-1]); x = len(M) - 1
    if not (C.ok and T.ok): return cnt, ex
    def X(tag, info=''):
        cnt[tag] += 1
        if tag not in ex or len(M) < ex[tag][0]: ex[tag] = (len(M), ms(M), str(info)[:300])
    vOpt = lambda p: C.v(p) if p is not None else Z
    for i in range(x - 1):
        if M[i][1] == 0 or M[i][2] != 0: continue
        k = C.upg(i)
        if k is None: continue
        w = T.v(k)
        if lhdE(w, C.v(k)) or D.CS(w): continue
        pi, pk = C.e.par(0, i), C.e.par(0, k)
        X('wcu k=i+1:%d P0i=P0k:%d P0k=P1i:%d WCS2 at k:%d at i:%d v(P0k)<=v(P0i):%d' % (k == i + 1, pi == pk, pk == C.e.par(1, i),
          pv2.WCS2(vOpt(pk), w), pv2.WCS2(vOpt(pi), w), le(vOpt(pk), vOpt(pi))), (i, k))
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
    sel = [f for f in sets if f.split('/')[-1][:-4] in names]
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
