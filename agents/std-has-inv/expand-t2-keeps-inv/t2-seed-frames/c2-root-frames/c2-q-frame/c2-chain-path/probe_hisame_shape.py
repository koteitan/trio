"""c2-chain-path (2026-12-11): probe_hisame_col.py split by the root shape of mode P of probe_hiwhy.py.
Shape S(b): CL(b) = [lc], upg(lc) = b, P_1(last counted child of lc) = lc.  Later child L(a, b): a has a child after b
(all such children are upgrade targets and topped).  Is S(b) and L(a, b) and col d = col b enough for the copies?
---
probe_hisame_col.py: hiSame with the same column, on every standard matrix.  As probe_hisame_std.py: every
column a whose counted children end with d, b (b the last), CL(b) nonempty, and the last summand t of the argument of
o(b) high (t >= Omega_{v(b)+1}).  Split by col d = col b.  When the columns agree: is v(d) = v(b); for row 2 nonzero, are
the children of d and b paired (same number, bump children at the same positions) with copied bump subtrees (the
Lean SubCopy: columns, children offsets, isUpg, Corr of P_1 and of the upgrade target), and bumpW(d) = bumpW(b); for row 2
zero, the same upgrade target.  The question: is "col d = col b" enough for v(d) = v(b) outside the C2 frame?  Also split by whether a has a child
after b (in the C2 frame, q comes after c0 and is an upgrade target and topped).
usage: nice -n 15 python3 probe_hisame_col.py SET.pkl [procs] [stride]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, succ
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def last_summand(t):
    while t[2]: t = t[2]
    return (t[0], t[1], Z)
def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SROT: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    n = len(M)
    ups = {}
    for k in range(n):
        u = C.upg(k)
        if u is not None: ups.setdefault(u, []).append(k)
    def sub_end(j):
        e = j + 1
        while e < n and M[e][0] > M[j][0]: e += 1
        return e
    def subcopy(a1, a2):
        e1, e2 = sub_end(a1), sub_end(a2); sz = e1 - a1
        if e2 - a2 != sz: return False
        def corr(i, j):
            if i is None or j is None: return i is None and j is None
            return i == j or (a1 <= i < a1 + sz and j - a2 == i - a1)
        for t in range(sz):
            if M[a1 + t] != M[a2 + t]: return False
            if [c - a1 for c in C.ch(a1 + t)] != [c - a2 for c in C.ch(a2 + t)]: return False
            if bool(ups.get(a1 + t)) != bool(ups.get(a2 + t)): return False
            if not corr(C.e.par(1, a1 + t), C.e.par(1, a2 + t)): return False
            if not corr(C.upg(a1 + t), C.upg(a2 + t)): return False
        return True
    for a in range(n):
        cl = C.CL(a)
        if len(cl) < 2: continue
        b = cl[-1]; d = cl[-2]
        if not C.CL(b): continue
        sb, yb, _ = C.o(b)
        if not yb: continue
        if lt(last_summand(yb), (succ(C.v(b)), Z, Z)): continue
        same = M[d] == M[b]
        ok = C.v(d) == C.v(b)
        if not same:
            key = 'high, col d != col b: v(d) = v(b) %s' % ok
        elif M[b][2] != 0:
            chd, chb = C.ch(d), C.ch(b)
            pair = len(chd) == len(chb) and all(
                (M[x] == C.e.bump(d)) == (M[y] == C.e.bump(b)) and (M[x] != C.e.bump(d) or subcopy(x, y))
                for x, y in zip(chd, chb))
            key = 'high, col d = col b, row 2 = 1: v(d) = v(b) %s; bump subtrees copied %s; bumpW same %s; a = 0 %s' % (
                ok, pair, C.bumpW(d) == C.bumpW(b), a == 0)
        else:
            key = 'high, col d = col b, row 2 = 0: v(d) = v(b) %s; same upgrade target %s; upg(b) = a %s' % (
                ok, C.upg(d) == C.upg(b), C.upg(b) == a)
        later = [c for c in C.ch(a) if c > b]
        key += '; a has a child after b %s' % bool(later)
        if later:
            key += ' (upgrade target and topped %s)' % all(c in C.e.upgs and C.e.topped(c) for c in later)
        clb = C.CL(b); S = False
        if len(clb) == 1 and C.upg(clb[0]) == b:
            cll = C.CL(clb[0]); S = bool(cll) and C.e.par(1, cll[-1]) == clb[0]
        key += '; S(b) %s' % S
        key += '; a child between d and b %s' % any(d < c < b for c in C.ch(a))
        cnt[key] += 1; keep(ex, key, (len(M), ms(M), a, d, b))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); best = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for k, v in e.items(): keep(best, k, v)
    return tot, best
if __name__ == '__main__':
    f = sys.argv[1]; data = pickle.load(open(f, 'rb'))
    if isinstance(data, dict): data = list(data.values()) if not isinstance(next(iter(data)), tuple) else list(data.keys())
    stride = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    data = data[::stride]
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 200] for i in range(0, len(data), 200)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('set', f.split('/')[-1], 'stride', stride, 'matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
