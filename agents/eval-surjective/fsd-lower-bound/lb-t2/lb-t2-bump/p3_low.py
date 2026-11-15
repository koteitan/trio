"""lb-t2-bump probe 3 (2026-11-15): the calls where the lower bound fails (the low set) and the true bases, n = 2..NMAX.
A < SRO, x last column (e2 = 1), q = P_0(x), col x = bump q, p = P_0(q).
Sub-class: B1 = q counted at p; B2 = q uncounted at p as an upgrade target that is topped; B3 = q is a bump child of p.
changed = calls (b, i), i < x, whose value differs in some N = A[n]. Low = changed calls where the LB fails for some n.
TrueBase = changed calls outside Low with a dependency (in A) in Low, or with no changed dependency at all.
Checks: UB at every changed call; every changed call outside Low and TrueBase has exactly one changed dependency and it
is outside Low; path type of eval(A).
usage: CAP=6000 NMAX=5 nice -n 15 python3 p3_low.py std_a.pkl ..."""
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
from depbranch import deps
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
    def tag(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None or M[x] != CA.e.bump(q): return cnt, ex
    p = CA.e.par(0, q)
    if p is None: tag('q is a root'); return cnt, ex
    if M[q] == CA.e.bump(p): sub = 'B3'
    elif CA.counted(p, q): sub = 'B1'
    else: sub = 'B2'
    cnt['sub ' + sub] += 1
    pt = PL.path(CA.e.value())
    cnt['%s path %s' % (sub, pt[0] if pt else None)] += 1
    note('%s CL(q) empty' % sub, CA.CL(q) == [])
    calls = [(k, i) for i in range(x) for k in ('o', 'v')]
    dp = {u: [w for w in deps(CA, M, u) if w[1] < x] for u in calls}
    val = lambda C, c: C.o(c[1]) if c[0] == 'o' else C.v(c[1])
    changed = set(); low = set()
    for n in range(2, NMAX + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N not ok'] += 1; continue
        eta = natT(n - 2)
        for u in calls:
            old, new = val(CA, u), val(CN, u)
            if old == new: continue
            changed.add(u)
            if not PL.le(PL.fsD(old, eta), new): low.add(u)
            note('%s UB' % sub, PL.le(new, old), (n, u))
    def kind(u):
        k_, i = u
        return '(%s,%s)' % (k_, 'q' if i == q else ('p' if i == p else ('x-1' if i == x - 1 else '*')))
    tag('%s low = %s' % (sub, sorted(kind(u) for u in low)), sorted(low))
    base = set()
    for u in changed - low:
        cd = [w for w in dp[u] if w in changed]
        if any(w in low for w in cd) or not cd: base.add(u)
    tag('%s true bases = %s' % (sub, sorted(kind(u) for u in base)), sorted(base))
    for u in changed - low - base:
        cd = [w for w in dp[u] if w in changed]
        note('%s above: one changed dep' % sub, len(cd) == 1, (u, cd))
    # closure of the bases upward covers changed - low
    D = set(base); ch = True
    while ch:
        ch = False
        for u in calls:
            if u not in D and u not in low and any(w in D for w in dp[u]): D.add(u); ch = True
    note('%s changed - low = closure of true bases' % sub, D == changed - low, sorted((changed - low) ^ D))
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
