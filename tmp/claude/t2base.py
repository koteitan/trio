"""t = 2 base frontier (2026-11-15). A below SRO, x last column with e2 = 1, N = A[n] (n = 2, 3), eta = natT(n-2).
Frontier = changed calls (b, i), i < x, none of whose dependencies with column < x changed
(the change enters from the columns >= x or from a change of structure).
For each frontier call: its kind relative to x (q = P_0(x), x-1, ...), and the sandwich there.
Also the class of x: bump child of q / upgraded by x-1 / counted at q."""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
import probe as PL
import trio
from pv2 import load
from depbranch import deps
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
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
    xb = M[x] == CA.e.bump(q)
    xu = CA.upg(x - 1) == x
    cls = 'bump' if xb else ('upg' if xu else 'cnt')
    cnt['class x: %s' % cls] += 1
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: continue
        eta = natT(n - 2)
        val = lambda C, c: C.o(c[1]) if c[0] == 'o' else C.v(c[1])
        changed = {(k_, i) for i in range(x) for k_ in ('o', 'v') if val(CA, (k_, i)) != val(CN, (k_, i))}
        for call in changed:
            dp = [w for w in deps(CA, M, call) if w[1] < x]
            if any(w in changed for w in dp): continue
            k_, i = call
            rel = 'q' if i == q else ('x-1' if i == x - 1 else ('P0q' if CA.e.par(0, q) == i else 'other'))
            key = '%s frontier (%s,%s)' % (cls, k_, rel)
            cnt[key] += 1
            if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), (n, call))
            old, new = val(CA, call), val(CN, call)
            note('%s (%s,%s) LB' % (cls, k_, rel), PL.le(PL.fsD(old, eta), new), (n, call))
            note('%s (%s,%s) UB' % (cls, k_, rel), lt(new, old), (n, call))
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
