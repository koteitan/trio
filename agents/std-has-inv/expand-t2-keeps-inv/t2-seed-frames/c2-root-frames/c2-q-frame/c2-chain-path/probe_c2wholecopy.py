"""c2-chain-path (2026-12-11): is the whole subtree of d a copy of the whole subtree of c0 (SubCopy of V3SubCopy.lean:
columns, children at the same offsets, isUpg, Corr of P_1 and of the upgrade target) at the C2 root steps with the
premise of RootHiSame and |CL(r)| >= 2?  Split by the field that fails first.  The upgrade of the last column to the
column right after the block (on both sides) is allowed and reported.  At the links (a = c0) the same for d, b.
usage: nice -n 15 python3 probe_c2wholecopy.py SET.pkl"""
import sys, os, pickle, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..')); sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']: sys.path.insert(0, p)
import probe_c2res as PR
from probe_inv3_prefix import Z, lt, succ
def last_summand(t):
    while t[2]: t = t[2]
    return (t[0], t[1], Z)
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
f = sys.argv[1]; ms = pickle.load(open(f, 'rb'))
cnt = collections.Counter(); ex = {}
for M in ms:
    M = [tuple(c) for c in M]
    res = PR.c2(M)
    if res is None: continue
    C, r, q, Lc0, c0 = res
    n = len(M)
    ups = {}
    for k in range(n):
        u = C.upg(k)
        if u is not None: ups.setdefault(u, []).append(k)
    def end(j):
        e = j + 1
        while e < n and M[e][0] > M[j][0]: e += 1
        return e
    def high(b):
        if not C.CL(b): return False
        s_, y, _ = C.o(b)
        return bool(y) and not lt(last_summand(y), (succ(C.v(b)), Z, Z))
    def subcopy(a1, a2):
        sz = end(a1) - a1
        if end(a2) - a2 != sz: return 'size'
        def corr(i, j):
            if i is None or j is None: return i is None and j is None
            return i == j or (a1 <= i < a1 + sz and j - a2 == i - a1)
        for t in range(sz):
            if M[a1 + t] != M[a2 + t]: return 'col'
        for t in range(sz):
            if [c - a1 for c in C.ch(a1 + t)] != [c - a2 for c in C.ch(a2 + t)]: return 'children'
        for t in range(sz):
            if not corr(C.e.par(1, a1 + t), C.e.par(1, a2 + t)): return 'P_1'
        for t in range(sz):
            if not corr(C.upg(a1 + t), C.upg(a2 + t)):
                if t == sz - 1 and C.upg(a1 + t) == a1 + sz and C.upg(a2 + t) == a2 + sz:
                    continue
                return 'upg at offset %s (%s / %s)' % ('last' if t == sz - 1 else 'inner', C.upg(a1 + t), C.upg(a2 + t))
        for t in range(sz):
            if bool(ups.get(a1 + t)) != bool(ups.get(a2 + t)): return 'isUpg at offset %s' % ('0' if t == 0 else '>0')
        return 'copy, except that the last column upgrades to the column right after the block on both sides' if C.upg(a1 + sz - 1) == a1 + sz else 'copy'
    cl = C.CL(r)
    if len(cl) >= 2 and cl[-1] == c0 and high(c0):
        k = 'root: ' + subcopy(cl[-2], c0)
        cnt[k] += 1
        if k not in ex or n < ex[k][0]: ex[k] = (n, mstr(M), r, cl[-2], c0, q)
    a = c0
    for _ in range(n):
        cla = C.CL(a)
        if not cla: break
        b = cla[-1]
        if b == q - 1: break
        if len(cla) >= 2 and high(b):
            k = 'link (a = c0 %s): %s' % (a == c0, subcopy(cla[-2], b))
            cnt[k] += 1
            if k not in ex or n < ex[k][0]: ex[k] = (n, mstr(M), a, cla[-2], b, q)
        a = b
print('set', f.split('/')[-1], 'matrices', len(ms))
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()): print('EX', k, v)
