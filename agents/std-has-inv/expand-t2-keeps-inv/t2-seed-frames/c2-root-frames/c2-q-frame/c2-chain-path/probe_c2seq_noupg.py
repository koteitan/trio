"""c2-chain-path (2026-12-11): probe_c2seq.py without the condition 'upg(x - 1) defined' of the C2 frame.  Matrices with
row 2 of x equal to 1, r = P_2(x), q = P_0(x) != r, CL(r) nonempty with last counted child c0 != q, and |CL(r)| >= 2;
split by whether upg(x - 1) is defined (C2 proper), by the shape S(c0) of mode P, and by seq(d) = seq(c0).
usage: nice -n 15 python3 probe_c2seq_noupg.py SET.pkl [stride]"""
import sys, os, pickle, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..')); sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']: sys.path.insert(0, p)
import probe_c2res as PR
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
f = sys.argv[1]; ms = pickle.load(open(f, 'rb'))
if isinstance(ms, dict): ms = list(ms.values()) if not isinstance(next(iter(ms)), tuple) else list(ms.keys())
stride = int(sys.argv[2]) if len(sys.argv) > 2 else 1
ms = ms[::stride]
cnt = collections.Counter(); ex = {}
for M in ms:
    M = [tuple(c) for c in M]
    if not M < PR.SRO: continue
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: continue
    C = PR.A.ctx(M)
    if not C.ok: continue
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: continue
    cl = C.CL(r)
    if not cl or cl[-1] == q or len(cl) < 2: continue
    c0 = cl[-1]; d = cl[-2]; n = len(M)
    def end(j):
        e = j + 1
        while e < n and M[e][0] > M[j][0]: e += 1
        return e
    def S(b):
        clb = C.CL(b)
        if len(clb) != 1 or C.upg(clb[0]) != b: return False
        cll = C.CL(clb[0]); return bool(cll) and C.e.par(1, cll[-1]) == clb[0]
    if not S(c0): continue
    k = 'S(c0); upg(x-1) defined %s; seq(d) = seq(c0) %s' % (C.upg(x - 1) is not None, M[d:end(d)] == M[c0:end(c0)])
    cnt[k] += 1
    if k not in ex or n < ex[k][0]: ex[k] = (n, mstr(M), r, d, c0, q)
print('set', f.split('/')[-1], 'stride', stride, 'matrices', len(ms))
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()): print('EX', k, v)
