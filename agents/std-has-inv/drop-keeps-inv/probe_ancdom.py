"""drop-keeps-inv/upg-abs: a statement about M alone that would give the weak side of ua.
AncDom(p, m): m is a P_1-ancestor of p (m = P_1(P_1(...p))).  WCS2 (v p) (v m):
  at every level u <= v(p), a component of v(m) is at most Om(v m) or at most a component of v(p).
AncDom1 is the case m = P_1(p).  UpgSide at x-1 follows from AncDom(P_0(x-1), P_1(x-1)) when P_1(x-1) is a
P_1-ancestor of P_0(x-1) (then comps u (V+1) = comps u V + comps u 1).
Counts: pairs, failures; and the same with the bound Om(v m + 1)."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le
from lhd_exact import comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms
def wcs2b(a, w, bound):
    for u in D.levels(a, w):
        mx = D.tmax(comps(u, a))
        for g in comps(u, w):
            if not (le(g, bound) or le(g, mx)): return False
    return True
def probe(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 2: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    def X(tag, info=''):
        cnt[tag] += 1
        if tag not in ex or len(M) < ex[tag][0]: ex[tag] = (len(M), ms(M), str(info)[:300])
    n = len(M)
    for p in range(n):
        if M[p][1] == 0: continue
        vp = C.v(p); m = C.e.par(1, p); d = 0
        while m is not None:
            d += 1; vm = C.v(m)
            if vm != Z:
                k = 'AncDom1' if d == 1 else 'AncDom'
                cnt[k + '.pairs'] += 1
                if not wcs2b(vp, vm, (vm, Z, Z)):
                    X(k + '.FAIL', (p, m))
                    if not wcs2b(vp, vm, (Y.add(vm, ONE), Z, Z)): X(k + '.FAIL also with Om(v m + 1)', (p, m))
            m = C.e.par(1, m)
    # the pair of ua
    x = n - 1; i = x - 1
    if i >= 0 and C.upg(i) is not None:
        p0 = C.e.par(0, i); p1 = C.e.par(1, i)
        q = p0; on = False
        while q is not None:
            if q == p1: on = True; break
            q = C.e.par(1, q)
        cnt['ua: P_1(x-1) on the P_1 chain of P_0(x-1): %s' % on] += 1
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
