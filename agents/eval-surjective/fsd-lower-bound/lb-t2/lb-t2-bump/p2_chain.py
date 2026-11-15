"""lb-t2-bump probe 2 (2026-11-15): the sandwich along the chain above the base (v, q), for n = 2..NMAX.
A < SRO, x last column (e2 = 1), q = P_0(x), col x = bump q.
D = the calls (b, i), i < x, that reach (v, q) along the dependencies of A (including (v, q)).
For each call of D and each n: LB = fsD(old, n-2) <= new, UB = new <= old.
Reports, per kind of call (relative to q: (v,q), (o,q), (o,P0q), (v,P0q), other) and per n, the counts of LB/UB failures,
and the lowest calls from which the LB holds upward.
usage: CAP=6000 NMAX=5 nice -n 15 python3 p2_chain.py std_a.pkl ..."""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
import probe as PL
import trio
import ytosk_eval as Y
from pv2 import load
from depbranch import deps, nxt
NMAX = int(os.environ.get('NMAX', '5'))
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
    if q is None or M[x] != CA.e.bump(q): return cnt, ex
    cnt['bump'] += 1
    note('CL(q) empty', CA.CL(q) == [], None)
    p = CA.e.par(0, q)
    base = ('v', q)
    calls = [(k, i) for i in range(x) for k in ('o', 'v')]
    dp = {u: [w for w in deps(CA, M, u) if w[1] < x] for u in calls}
    D = {base}; ch = True; lev = {base: 0}
    while ch:
        ch = False
        for u in calls:
            if u not in D and any(w in D for w in dp[u]):
                D.add(u); ch = True
                lev[u] = 1 + min(lev[w] for w in dp[u] if w in D)
    def kind(u):
        k_, i = u
        return '(%s,%s)' % (k_, 'q' if i == q else ('P0q' if i == p else 'other'))
    val = lambda C, c: C.o(c[1]) if c[0] == 'o' else C.v(c[1])
    for n in range(2, NMAX + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N not ok'] += 1; continue
        eta = natT(n - 2)
        okLB = {}
        for u in D:
            old, new = val(CA, u), val(CN, u)
            lb = PL.le(PL.fsD(old, eta), new); ub = PL.le(new, old)
            okLB[u] = lb
            note('n=%d %s lev=%d LB' % (n, kind(u), min(lev[u], 4)), lb, (n, u))
            note('n=%d %s UB' % (n, kind(u)), ub, (n, u))
        # the lowest level from which LB holds upward
        bad = [lev[u] for u in D if not okLB[u]]
        cnt['n=%d highest failing level = %s' % (n, max(bad) if bad else 'none')] += 1
        if p is not None:
            cnt['n=%d (o,P0q) in D=%s' % (n, ('o', p) in D)] += 1
            cnt['n=%d q counted at p=%s, q bump child of p=%s' % (n, CA.counted(p, q), M[q] == CA.e.bump(p))] += 1
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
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
