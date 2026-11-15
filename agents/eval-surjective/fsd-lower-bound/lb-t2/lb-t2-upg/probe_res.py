"""lb-t2-upg probe 3 (2026-11-15): the residual HUpgA and its parts, on the class upg (sv: q = P_0(x) = P_2(x),
x - 1 upgrades to x). A below SRO, T = A.take(x), V = v_A(q), V1 = V + 1, X1 = arg of o_T(q), XA = arg of o_A(q),
E_k = fsD(XA, k), S_k = sh(V, V1, .)^k (X1), J = number of trailing ones of V.
  U1: E_k <= S_k                     (the residual; with S_k < S_{k+1} it gives E_k < S_{k+1} = arg of o_{A[k+2]}(q))
  U2: XA != 0 and XA is not a successor
  a : E_k <= X1 for k <= J+1 ; a= : E_{J+1} == X1
  b : E_{k+1} <= sh(E_k) for k >= J+1 ; b= : equality
  c : isOT(E_k)
  N : arg of o_{A[n]}(q) == S_{n-1}  (n = 2..NMAX; the Lean theorem seed_r_value_svV3)
usage: CAP=20000 KMAX=6 NMAX=4 python3 probe_res.py <set names...>   (all sets if no name; BIG=1 includes sets > 100 MB)"""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, ONE, isOT, isSucc
import probe as PL
import trio
import ytosk_eval as Y
from pv2 import load
le = PL.le
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def fin(t):
    n = 0
    while t:
        n = n + 1 if (t[0] == Z and t[1] == Z) else 0
        t = t[2]
    return n
KMAX = int(os.environ.get('KMAX', '6')); NMAX = int(os.environ.get('NMAX', '4'))
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok=True, info=None):
        k2 = '%s=%s' % (key, ok); cnt[k2] += 1
        if k2 not in ex or len(M) < ex[k2][0]: ex[k2] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    try:
        CA = Ctx(M)
    except RecursionError:
        return cnt, ex
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None: return cnt, ex
    cnt['t2 matrices'] += 1
    if CA.upg(x - 1) != x: return cnt, ex
    note('upg: x is not bump of q', M[x] != CA.e.bump(q))
    note('upg: q = P2(x)', q == CA.e.par(2, x))
    T = M[:x]; CT = Ctx(T)
    V = CA.v(q); V1 = Y.sf(Y.add(V, ONE)); J = fin(V)
    XA = CA.o(q)[1]; X1 = CT.o(q)[1]
    note('CA.o(q) = psi_V(XA), CT.o(q) = psi_V(X1)', CA.o(q)[0] == V and CT.o(q)[0] == V and not CA.o(q)[2])
    note('U2: XA != 0 and not succ', XA != Z and not isSucc(XA))
    E = [PL.fsD(XA, natT(k)) for k in range(KMAX + 2)]
    S = [X1]
    for k in range(KMAX + 1): S.append(sh(V, V1, S[-1]))
    for k in range(KMAX + 1):
        note('U1: E_k <= S_k', le(E[k], S[k]), k)
        note('c: isOT(E_k)', isOT(E[k]), k)
        note('S_k < S_{k+1}', lt(S[k], S[k + 1]), k)
        if k <= J + 1: note('a: E_k <= X1 (k <= J+1)', le(E[k], X1), k)
        if k >= J + 1:
            note('b: E_{k+1} <= sh(E_k) (k >= J+1)', le(E[k + 1], sh(V, V1, E[k])), k)
            note('b=: E_{k+1} == sh(E_k) (k >= J+1)', E[k + 1] == sh(V, V1, E[k]), k)
    note('a0: E_0 < X1', lt(E[0], X1))
    note('a=: E_{J+1} == X1', E[J + 1] == X1, J)
    for n in range(2, NMAX + 1):
        N = [tuple(c_) for c_ in trio.expand([list(c_) for c_ in M], n)]
        try:
            CN = Ctx(N)
        except RecursionError:
            note('N recursion'); break
        if not CN.ok: note('N not ok'); break
        note('N: arg of o_N(q) == S_{n-1}', CN.o(q) == (V, S[n - 1], Z), n)
        note('LB strict at (o,q)', lt(PL.fsD(CA.o(q), natT(n - 2)), CN.o(q)), n)
        note('UB at (o,q)', lt(CN.o(q), CA.o(q)), n)
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0')); BIG = os.environ.get('BIG', '0') == '1'
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names: sets = [f for f in sets if f.split('/')[-1] in names]
    else: sets = [f for f in sets if (os.path.getsize(f) > 100e6) == BIG]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            sub = collections.Counter()
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c); sub.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print('SET', f.split('/')[-1], len(data), 't2', sub['t2 matrices'], 'upg', sub['upg: q = P2(x)=True'],
                  'U1 fail', sub['U1: E_k <= S_k=False'], flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()):
        if k.endswith('=False'): print('EX', k, v)
