"""The boundary facts of the copies at t = 2 (T2CopyRes, the hypothesis HCopy2K of V3ASibK) at the two
t = 2 steps of agent QN (CexV.M, CexF.M), 2026-11-16.  K = the step matrix, r = P_2(x), L = x - r,
N = K[n], P = K[n-1] (n = 2, 3, 4), sigma the valuation of N, rho of P, guard(i) = le1 P r i:
  T2GuardVal (a): i >= r guarded, d a counted child of i, d not guarded  =>  not v_P(r) < v_P(d)
  T2GuardVal (b): i > r guarded, j a bump child of i, k a child of j, k not guarded  =>  not v_P(r) < v_P(k)
  T2Base: i > r, t = P_1(i) or t = upg(i), t < r  =>  v_N(t) = v_P(t)
  v_N(r + L) is in standard form, and v_P(r) < v_N(r + L)."""
from common import *
from qn_check import mats
def guard(P, r, i): return trio.is_ancestor([list(c) for c in P], 1, r, i)
def check(name, K):
    x = len(K) - 1
    assert K[x][2] != 0
    CK = Ctx(K); r = CK.e.par(2, x); L = x - r
    Cs = {1: Ctx(K[:x])}
    print('==', name, 'columns', len(K), 'r', r, 'L', L)
    for n in (2, 3, 4):
        N = [tuple(c) for c in trio.expand([list(c) for c in K], n)]
        Cs[n] = Ctx(N); CN, CP = Cs[n], Cs[n - 1]; P = CP.M
        cnt = collections.Counter()
        g = {i: guard(P, r, i) for i in range(len(P))}
        for i in range(r, len(P)):
            if not g[i]: continue
            for d in CP.ch(i):
                if CP.counted(i, d) and not g[d]:
                    cnt['GuardVal a'] += 1
                    if lt(CP.v(r), CP.v(d)): cnt['GuardVal a FAIL'] += 1
            if i > r:
                for j in CP.ch(i):
                    if P[j] == CP.e.bump(i):
                        for k in CP.ch(j):
                            if not g[k]:
                                cnt['GuardVal b'] += 1
                                if lt(CP.v(r), CP.v(k)): cnt['GuardVal b FAIL'] += 1
        for i in range(r + 1, len(P)):
            for t in {CP.e.par(1, i), CP.upg(i)}:
                if t is not None and t < r:
                    cnt['Base'] += 1
                    if CN.v(t) != CP.v(t): cnt['Base FAIL'] += 1
        cnt['isOT v_N(r+L)'] += 1
        if not isOT(CN.v(r + L)): cnt['isOT FAIL'] += 1
        cnt['v_P(r) < v_N(r+L)'] += 1
        if not lt(CP.v(r), CN.v(r + L)): cnt['V<V\' FAIL'] += 1
        print('   n', n, 'columns of N', len(N), dict(cnt))
q = mats('V3AQNCexQN.lean')
check('CexV.M', q[0]); check('CexF.M', q[1])
