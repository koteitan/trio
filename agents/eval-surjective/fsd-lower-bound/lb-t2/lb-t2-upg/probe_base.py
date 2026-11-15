"""lb-t2-upg probe 2 (2026-11-15): the frame of q = P_0(x) in N = A[n] for the class upg.
T = A.take(x) = A[1]. X_m = the argument of o_{A[m]}(q) (X_1 = the argument of o_T(q)). V = v_A(q), V1 = V + 1.
E_k = fsD(X_A, k), X_A = the argument of o_A(q)."""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, ONE, isOT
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
def step(a, b, s, y):
    if lt(b, y) and lt((a, Z, Z), (s, y, Z)):
        t = Y.cut(Y.add(s, ONE), y); return Y.add(t, Y.sub((s, y, Z), (s, t, Z)))
    return Y.add(b, (s, y, Z))
def fin(t):
    n = 0
    while t:
        n = n + 1 if (t[0] == Z and t[1] == Z) else 0
        t = t[2]
    return n
NMAX = int(os.environ.get('NMAX', '5'))
def anc0(C, a, b):
    while b is not None:
        if b == a: return True
        b = C.e.par(0, b)
    return False
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok=True, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        k2 = '%s=%s' % (key, ok)
        if k2 not in ex or len(M) < ex[k2][0]: ex[k2] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None: return cnt, ex
    if M[x] == CA.e.bump(q) or CA.upg(x - 1) != x: return cnt, ex
    cnt['class upg'] += 1
    T = M[:x]; CT = Ctx(T)
    V = CA.v(q); V1 = Y.sf(Y.add(V, ONE)); j = fin(V)
    note('q = P2(x) = P1(x) = P1(x-1)', q == CA.e.par(2, x) == CA.e.par(1, x) == CA.e.par(1, x - 1))
    note('e2(q) = 0', M[q][2] == 0)
    cl = CA.CL(q)
    note('CL_A(q) nonempty', bool(cl))
    if not cl: return cnt, ex
    c = cl[-1]
    note('x-1 below c = last CL_A(q)', anc0(CA, c, x - 1))
    note('ch_A(q) ends with [.., c, x]', CA.ch(q)[-2:] == [c, x])
    note('CL_T(q) == CL_A(q)', CT.CL(q) == cl)
    note('o_T(d) == o_A(d), d in CL_A(q)[:-1]', all(CT.o(d) == CA.o(d) for d in cl[:-1]))
    note('v_T(q) == V', CT.v(q) == V)
    note('v_T(c) == v_A(c)', CT.v(c) == CA.v(c))
    note('o_T(c) < o_A(c)', lt(CT.o(c), CA.o(c)))
    XA = CA.o(q)[1]; X = {1: CT.o(q)[1]}
    note('V finite part j = %d' % j)
    note('v_A(x-1) == sf(V + w)', CA.v(x - 1) == Y.sf(Y.add(V, Y.omega(ONE))))
    E = {k: PL.fsD(XA, natT(k)) for k in range(0, NMAX + 1)}
    for k in range(0, NMAX):
        note('fsD(o_A(q),k) == psi_V(E_k)', PL.fsD(CA.o(q), natT(k)) == (V, E[k], Z))
        note('E_k < E_{k+1}', lt(E[k], E[k + 1]), k)
    note('E_{j+1} == X_1', E[j + 1] == X[1], j)
    note('E_{j+1} <= X_1', le(E[j + 1], X[1]), j)
    preT = X[1]
    for n in range(2, NMAX + 1):
        N = [tuple(c_) for c_ in trio.expand([list(c_) for c_ in M], n)]
        CN = Ctx(N)
        if not CN.ok: note('N not ok'); break
        k = n - 2
        note('CL_N(q) == CL_A(q) + [x]', CN.CL(q) == cl + [x])
        note('o_N(d) == o_T(d), d in CL_A(q)', all(CN.o(d) == CT.o(d) for d in cl))
        note('v_N(q) == V', CN.v(q) == V)
        note('v_N(x) == V + 1', CN.v(x) == V1)
        X[n] = CN.o(q)[1]
        Y1 = CN.o(x)[1]
        note('o_N(x) arg == sh(V, V+1, X_{n-1})', Y1 == sh(V, V1, X[n - 1]), n)
        trig = lt(preT, Y1)
        note('trigger at x in N', trig, n)
        note('X_n == step(V, X_1, V+1, sh X_{n-1})', X[n] == step(V, preT, V1, sh(V, V1, X[n - 1])), n)
        note('X_n >= sh(X_{n-1})', le(sh(V, V1, X[n - 1]), X[n]), n)
        note('X_n > X_{n-1}', lt(X[n - 1], X[n]), n)
        note('LB strict: fsD(o_A(q), k) < o_N(q)', lt(PL.fsD(CA.o(q), natT(k)), CN.o(q)), n)
        note('UB: o_N(q) < o_A(q)', lt(CN.o(q), CA.o(q)), n)
        note('E_k < X_{k+2}', lt(E[k], X[n]), n)
        note('E_k <= X_{k+1}', le(E[k], X[n - 1]), n)
        if k >= j + 1:
            note('E_k <= X_{k-j}', le(E[k], X[k - j]), n)
            note('E_k == X_{k-j}', E[k] == X[k - j], n)
            note('E_{k+1} <= sh(E_k), k>=j+1', le(E[k + 1], sh(V, V1, E[k])), n)
            note('E_{k+1} == sh(E_k), k>=j+1', E[k + 1] == sh(V, V1, E[k]), n)
        note('sh(X_{n-1}) == X_{n-1}', sh(V, V1, X[n - 1]) == X[n - 1], n)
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
    for k, v in sorted(exs.items()):
        if k.endswith('=False'): print('EX', k, v)
