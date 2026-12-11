"""c2-chain-path (2026-12-11): the whole subtrees at the C2 root.  For each C2 matrix of a set (probe_c2res.c2: r, q, c0),
with d the counted child of r before c0: is seq(d) = seq(c0) (seq(i) = the columns of the row-0 subtree of i), split by
the premise of RootHiSame ('high': CL(c0) nonempty and the last summand of arg o(c0) at least Omega_{v(c0)+1}), by
|CL(r)| >= 2, and by whether seq(q) is a proper prefix of seq(c0).  At the roots with |CL(r)| >= 2, also how seq(c0) differs from
seq(d) ('offset 1' means offset >= 1), and whether the counted children of r before c0 have equal subtrees; and the
shape S(b) of mode P of probe_hiwhy.py (CL(b) = [lc], upg(lc) = b, P_1 of the last counted child of lc is lc) at c0 and d.
usage: nice -n 15 python3 probe_c2seq.py SET.pkl"""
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
cnt = collections.Counter(); nc2 = 0
for M in ms:
    M = [tuple(c) for c in M]
    res = PR.c2(M)
    if res is None: continue
    nc2 += 1
    C, r, q, Lc0, c0 = res
    n = len(M)
    def end(j):
        e = j + 1
        while e < n and M[e][0] > M[j][0]: e += 1
        return e
    cl = C.CL(r)
    sq = M[q:end(q)]; sc = M[c0:end(c0)]
    pref = len(sq) < len(sc) and sc[:len(sq)] == sq
    high = False
    if C.CL(c0):
        s_, y, _ = C.o(c0)
        high = bool(y) and not lt(last_summand(y), (succ(C.v(c0)), Z, Z))
    two = len(cl) >= 2 and cl[-1] == c0
    eq = two and M[cl[-2]:end(cl[-2])] == sc
    cnt['high %s; |CL(r)| >= 2 %s; seq(d) = seq(c0) %s; seq(q) proper prefix of seq(c0) %s' % (high, two, eq, pref)] += 1
    if two:
        sd = M[cl[-2]:end(cl[-2])]
        if sd == sc: rel = 'equal'
        elif len(sc) < len(sd) and sd[:len(sc)] == sc: rel = 'seq(c0) a proper prefix of seq(d)'
        elif len(sd) < len(sc) and sc[:len(sd)] == sd: rel = 'seq(d) a proper prefix of seq(c0) (FAIL of SibSubDec)'
        else:
            i = next(i for i in range(min(len(sd), len(sc))) if sd[i] != sc[i])
            rel = 'first difference at offset %d, the column of c0 %s, in row %d' % (
                min(i, 1), 'smaller' if sc[i] < sd[i] else 'larger (FAIL of SibSubDec)', [k for k in range(3) if sc[i][k] != sd[i][k]][0])
        same = all(M[a:end(a)] == M[cl[0]:end(cl[0])] for a in cl[:-1])
        cnt['  root with |CL(r)| >= 2: high %s; %s; the counted children of r before c0 all equal %s' % (high, rel, same)] += 1
        def S(b):
            clb = C.CL(b)
            if len(clb) != 1 or C.upg(clb[0]) != b: return False
            cll = C.CL(clb[0]); return bool(cll) and C.e.par(1, cll[-1]) == clb[0]
        cnt['  root with |CL(r)| >= 2: high %s; seq(d) = seq(c0) %s; S(c0) %s; S(d) %s' % (high, sd == sc, S(c0), S(cl[-2]))] += 1
print('set', f.split('/')[-1], 'matrices', len(ms), 'C2', nc2)
for k, v in sorted(cnt.items()): print(v, k)
