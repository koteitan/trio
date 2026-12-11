"""c2-chain-path (2026-12-11): the upgrades at the bump subtrees of d and c0 at the C2 root steps with the premise of
RootHiSame and |CL(r)| >= 2.  For each bump child pair (a, a') of d and c0 (bump subtree blocks [a, a + s), [a', a' + s)):
per offset (inner or last), the kind of the pair (upg(a + t), upg(a' + t)): both none, the same column (before the
blocks or not), the same offset inside, or other.  Also: does a column outside the blocks upgrade into them?
usage: nice -n 15 python3 probe_bumpblock_upg.py SET.pkl"""
import sys, os, pickle, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..')); sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']: sys.path.insert(0, p)
import probe_c2res as PR
from probe_inv3_prefix import Z, lt, succ
def last_summand(t):
    while t[2]: t = t[2]
    return (t[0], t[1], Z)
f = sys.argv[1]; ms = pickle.load(open(f, 'rb'))
cnt = collections.Counter()
for M in ms:
    M = [tuple(c) for c in M]
    res = PR.c2(M)
    if res is None: continue
    C, r, q, Lc0, c0 = res
    n = len(M)
    cl = C.CL(r)
    if not (len(cl) >= 2 and cl[-1] == c0 and C.CL(c0)): continue
    s_, y, _ = C.o(c0)
    if not (y and not lt(last_summand(y), (succ(C.v(c0)), Z, Z))): continue
    d = cl[-2]
    def end(j):
        e = j + 1
        while e < n and M[e][0] > M[j][0]: e += 1
        return e
    ups = {}
    for k in range(n):
        u = C.upg(k)
        if u is not None: ups.setdefault(u, []).append(k)
    for a, a2 in zip(C.ch(d), C.ch(c0)):
        if M[a] != C.e.bump(d): continue
        sz = end(a) - a
        for t in range(sz):
            u1, u2 = C.upg(a + t), C.upg(a2 + t)
            if u1 is None and u2 is None: kind = 'both none'
            elif u1 is not None and u2 is not None and a <= u1 < a + sz and u2 - a2 == u1 - a: kind = 'same offset inside'
            elif u1 == u2: kind = 'same column, before both blocks %s' % (u1 < min(a, a2))
            else: kind = 'other (%s / %s)' % (u1, u2)
            cnt['bump block, offset %s: %s' % ('last' if t == sz - 1 else 'inner', kind)] += 1
            src1 = [k for k in ups.get(a + t, []) if not (a <= k < a + sz)]
            src2 = [k for k in ups.get(a2 + t, []) if not (a2 <= k < a2 + sz)]
            if src1 or src2:
                cnt['bump block: a column outside upgrades into offset %s (d side %d, c0 side %d)' % (t, len(src1), len(src2))] += 1
print('set', f.split('/')[-1], 'matrices', len(ms))
for k, v in sorted(cnt.items()): print(v, k)
