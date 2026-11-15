"""bump-c probe (2026-11-15): the residual `BumpBase SubC` (Ytosk/lean/Ytosk/V3ALbBC.lean) and the structure of the sub-class C.
A < SRO, x last column (e2 = 1), q = P_0(x), col x = bump q, r = P_2(x); sub-class C: q is not the last counted child of r.
For n = 2..NMAX, N = A[n], k = n - 2:
  BumpBase: fsD(o_A(r), k) < o_N(r);  o_A(r) = psi_{v(r)}(X) with X != 0 and X not a successor.
Structure (candidates for a proof of the base):
  upgrader of q is q - 1, o_A(q-1) = Om(v_A(q)); C1 (upg(x-1) = none) / C2;
  X_n = arg o_N(r), X_1 = arg o_{A.take x}(r), sh = sh_{V, s'} with V = v(r), s' = v_N(q):
  X_n = sh^{n-1}(X_1);  X_n >= sh^{n-1}(X_1);  fsD(X_M, k) < sh^{k+1}(X_1).
With QN=1 the same base is measured on the sub-class qn (it is proved there: base_qn).
usage: CAP=6000 NMAX=5 NP=2 nice -n 15 python3 p5_cbase.py std_a.pkl ...   (ALL=1: every set of the list)"""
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
NMAX = int(os.environ.get('NMAX', '5')); QN = os.environ.get('QN', '0') == '1'
le = PL.le
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def last(t):
    while t and t[2]: t = t[2]
    return t
ONE = (Z, Z, Z)
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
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
    r = CA.e.par(2, x)
    cl = CA.CL(r)
    isqn = bool(cl) and cl[-1] == q
    sub = 'qn' if isqn else 'C'
    cnt['bump sub-class %s' % sub] += 1
    if isqn and not QN: return cnt, ex
    note('%s P0(q) = r' % sub, CA.e.par(0, q) == r)
    oA = CA.o(r); V = CA.v(r)
    note('%s form: o_A(r) = psi_V(X), X != 0, X not succ' % sub,
         oA[2] == Z and oA[0] == V and oA[1] != Z and last(oA[1]) != ONE, Y.tstr(oA))
    XM = oA[1]
    if not isqn:
        c1 = CA.upg(x - 1) is None
        cnt['C%d' % (1 if c1 else 2)] += 1
        note('C: q in upgs, topped', q in CA.e.upgs and CA.e.topped(q))
        note('C: upg(q-1) = q', CA.upg(q - 1) == q)
        note('C: o_A(q-1) = Om(v_A(q))', CA.o(q - 1) == (CA.v(q), Z, Z))
        T1 = Ctx(M[:-1])
        if not T1.ok: cnt['take not ok'] += 1; return cnt, ex
        X1 = T1.o(r)[1]
    for n in range(2, NMAX + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N not ok'] += 1; continue
        k = n - 2; eta = natT(k)
        oN = CN.o(r)
        note('%s n=%d base: fsD(o_A(r), k) < o_N(r)' % (sub, n), lt(PL.fsD(oA, eta), oN), (n,))
        note('%s base UB: o_N(r) < o_A(r)' % sub, lt(oN, oA), (n,))
        if isqn: continue
        s1 = CN.v(q)
        Xn = oN[1]
        Zs = [X1]
        for _ in range(n): Zs.append(sh(V, s1, Zs[-1]))
        tag = 'C1' if c1 else 'C2'
        note('%s X_n = sh^(n-1)(X_1)' % tag, Xn == Zs[n - 1], (n, Y.tstr(Xn), Y.tstr(Zs[n - 1])))
        note('%s X_n >= sh^(n-1)(X_1)' % tag, le(Zs[n - 1], Xn), (n,))
        note('%s fsD(X_M, k) < sh^(k+1)(X_1)' % tag, lt(PL.fsD(XM, eta), Zs[k + 1]), (n,))
        note('%s fsD(X_M, k) < sh^k(X_1)' % tag, lt(PL.fsD(XM, eta), Zs[k]), (n,))
        note('%s fsD(X_M, k) <= sh^k(X_1)' % tag, le(PL.fsD(XM, eta), Zs[k]), (n,))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0')); NP = int(os.environ.get('NP', '2'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if os.environ.get('ALL', '0') != '1': sets = [f for f in sets if f.split('/')[-1] in names]
    else: sets = [f for f in sets if os.path.getsize(f) < int(os.environ.get('MAXMB', '100')) * 1024 * 1024]
    tot = collections.Counter(); exs = {}
    with Pool(NP) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print('# done', f.split('/')[-1], len(data), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
