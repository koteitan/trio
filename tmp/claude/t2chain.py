"""t = 2 dependency chain from the base call (2026-11-15). Base = the frontier call of t2base.py:
(o, q) if x is a counted child of q = P_0(x); (v, q) if x is a bump child of q; (v, x-1) if x-1 upgrades to x.
D2 = the calls (b, i), i < x, that reach the base along the dependencies of A.
Checks (N = A[2], A[3]): every call of D2 other than the base has exactly one dependency in D2, and it is the walk
successor; the calls of D2 change and the other calls (i < x) do not; the frame at a non-base call of D2 is the
same in N (children, counted flags, upg, par1, bump children and their children)."""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
import trio
from pv2 import load
from depbranch import deps, nxt
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None: return cnt, ex
    xb = M[x] == CA.e.bump(q); xu = CA.upg(x - 1) == x
    cls = 'bump' if xb else ('upg' if xu else 'cnt')
    base = ('v', q) if xb else (('v', x - 1) if xu else ('o', q))
    calls = [(k, i) for i in range(x) for k in ('o', 'v')]
    dp = {u: [w for w in deps(CA, M, u) if w[1] < x] for u in calls}
    D = {base}; ch = True
    while ch:
        ch = False
        for u in calls:
            if u not in D and any(w in D for w in dp[u]): D.add(u); ch = True
    for u in D:
        if u == base: continue
        ind = [w for w in dp[u] if w in D]
        note('%s one dep in D2' % cls, len(ind) == 1, (u, ind))
        if len(ind) == 1: note('%s dep is walk next' % cls, ind[0] == nxt(CA, M, u), (u, ind))
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: continue
        for (k, i) in calls:
            old = CA.o(i) if k == 'o' else CA.v(i)
            new = CN.o(i) if k == 'o' else CN.v(i)
            if (k, i) in D: note('%s D2 call changed' % cls, old != new, (n, (k, i)))
            else: note('%s nonD2 call same' % cls, old == new, (n, (k, i)))
        for (k, i) in D:
            if (k, i) == base: continue
            if k == 'o':
                same = CN.ch(i) == CA.ch(i) and all(CN.counted(i, d) == CA.counted(i, d) for d in CA.ch(i))
            else:
                same = (CN.upg(i) == CA.upg(i) and CN.e.par(1, i) == CA.e.par(1, i) and CN.ch(i) == CA.ch(i)
                        and all((N[d] == CN.e.bump(i)) == (M[d] == CA.e.bump(i)) and
                                (M[d] != CA.e.bump(i) or CN.ch(d) == CA.ch(d)) for d in CA.ch(i)))
            note('%s frame same (%s)' % (cls, k), same, (n, (k, i)))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(4) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
