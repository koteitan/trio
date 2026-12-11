"""c2-chain-path (2026-12-11): the upgrades at the bump subtrees of d and c0 at the C2 root steps with the premise of
RootHiSame and |CL(r)| >= 2.  For each bump child pair (a, a') of d and c0 (bump subtree blocks [a, a + s), [a', a' + s)):
per offset (inner or last), the kind of the pair (upg(a + t), upg(a' + t)): both none, the same column (before the
blocks or not), the same offset inside, or other.  Also: does a column outside the blocks upgrade into them?
Also (second run): the upg test at the parent d for the block columns with an upgrade, and at the links of the counted
path with the premise of hiSame whether the bump children of d and b are paired and their subtrees equal.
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
    rooths = False
    if len(cl) >= 2 and cl[-1] == c0 and C.CL(c0):
        s_, y, _ = C.o(c0)
        rooths = bool(y) and not lt(last_summand(y), (succ(C.v(c0)), Z, Z))
    d = cl[-2] if len(cl) >= 2 else None
    def end(j):
        e = j + 1
        while e < n and M[e][0] > M[j][0]: e += 1
        return e
    ups = {}
    for k in range(n):
        u = C.upg(k)
        if u is not None: ups.setdefault(u, []).append(k)
    blocks = [('root', d, c0)] if rooths else []
    aa = c0
    for _ in range(n):
        cla = C.CL(aa)
        if not cla: break
        bb = cla[-1]
        if bb == q - 1: break
        if len(cla) >= 2 and C.CL(bb):
            s2, y2, _ = C.o(bb)
            if y2 and not lt(last_summand(y2), (succ(C.v(bb)), Z, Z)): blocks.append(('link', cla[-2], bb))
        aa = bb
    for where, dd, cc in blocks:
      if where == 'link':
        pairs = [(a, a2) for a, a2 in zip(C.ch(dd), C.ch(cc)) if M[a] == C.e.bump(dd)]
        cnt['link: bump children paired (same number, same positions) %s' % (
            len(C.ch(dd)) == len(C.ch(cc)) and all((M[a] == C.e.bump(dd)) == (M[a2] == C.e.bump(cc)) for a, a2 in zip(C.ch(dd), C.ch(cc))))] += 1
      for a, a2 in zip(C.ch(dd), C.ch(cc)):
        if M[a] != C.e.bump(dd): continue
        sz = end(a) - a
        if where == 'link':
            same = M[a:a + sz] == M[a2:a2 + end(a2) - a2]
            cnt['link: bump subtrees equal %s' % same] += 1
            continue
        # the upg test at the parents d, c0 for each column n of the block
        for t in range(sz):
            nn = a + t
            m = C.e.par(1, nn)
            if C.upg(nn) is None or m is None: continue
            L = (M[m][0] + 1, M[nn][1], M[m][2] + 1)
            test = C.e.par(1, dd) == m and M[dd] == L and M[dd][0] < M[nn + 1][0]
            cnt['root: the upg test at the parent d, for a column of the bump block with an upgrade: %s' % test] += 1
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
