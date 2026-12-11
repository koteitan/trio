"""c2-chain-path (2026-12-11): whole subtrees at the links of the counted path.  For each C2 matrix (probe_c2res.c2), walk
from c0: a -> b with b the last counted child of a, until b = q - 1 or CL(a) is empty.  At each link where b != q - 1,
CL(b) is nonempty, the last summand of arg o(b) is at least Omega_{v(b)+1} (the premise of hiSame) and b has an earlier
counted sibling d (the last one): is seq(d) = seq(b), and does the shape S(b) of mode P hold?
usage: nice -n 15 python3 probe_c2seq_links.py SET.pkl"""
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
    def end(j):
        e = j + 1
        while e < n and M[e][0] > M[j][0]: e += 1
        return e
    def S(b):
        clb = C.CL(b)
        if len(clb) != 1 or C.upg(clb[0]) != b: return False
        cll = C.CL(clb[0]); return bool(cll) and C.e.par(1, cll[-1]) == clb[0]
    a = c0; steps = 0
    while steps < n:
        steps += 1
        cl = C.CL(a)
        if not cl: break
        b = cl[-1]
        if b == q - 1: break
        if C.CL(b) and len(cl) >= 2:
            s_, y, _ = C.o(b)
            if y and not lt(last_summand(y), (succ(C.v(b)), Z, Z)):
                d = cl[-2]
                cnt['link with the premise: a = c0 %s; seq(d) = seq(b) %s; S(b) %s; v(d) = v(b) %s' % (
                    a == c0, M[d:end(d)] == M[b:end(b)], S(b), C.v(d) == C.v(b))] += 1
        a = b
print('set', f.split('/')[-1], 'matrices', len(ms))
for k, v in sorted(cnt.items()): print(v, k)
