"""lb-t2-bump term test (2026-11-15): the subscript sequence of the qn seed against fsD.
V, S standard; W' = omega(S), W = omega(S + 1), s' = V + W', s = V + W.
TL: V + W'*(j+1) <= shf_{V,s'}(V + W'*j)                              (j = 0..JMAX)
FL: fsD(s, k) <= V + W'*k                                              (k = 0..JMAX)
CL: for t0 standard with V < t0, t_{j+1} = shf_{V,s'}(t_j):  fsD(s, k) < t_k  and  fsD(s, k) < t_{k+1}
usage: python3 test_tq.py NV NS NT"""
import sys, collections
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude/lb')
from terms import *
import ytosk_eval as Y
NV, NS, NT = map(int, sys.argv[1:4]); JMAX = 3
terms, allt = gen(max(NV, NS, NT))
def upto(n): return [t for k in range(n + 1) for t in terms[k]]
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def mulT(t, n): return Z if n == 0 else app(t, mulT(t, n - 1))
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
def shf(V, V2, s): return Y.add(V2, sh(V, V2, Y.sub(s, V)))
cnt = collections.Counter(); ex = {}
def note(key, ok, info):
    cnt['%s=%s' % (key, ok)] += 1
    if not ok and (key not in ex or sum(map(size, info)) < sum(map(size, ex[key]))): ex[key] = info
Vs = upto(NV); Ss = upto(NS); Ts = upto(NT)
for V in Vs:
    for S in Ss:
        W1 = omega(S); W = omega(app(S, ONE))
        s1 = Y.add(V, W1); s = Y.add(V, W)
        if not (isOT(s1) and isOT(s)): cnt['skip not OT'] += 1; continue
        note('W1 single', W1[2] == Z, (V, S))
        for j in range(JMAX + 1):
            lhs = Y.add(V, mulT(W1, j + 1)); rhs = shf(V, s1, Y.add(V, mulT(W1, j)))
            note('TL', le(lhs, rhs), (V, S, natT(j)))
            note('FL', le(fsD(s, natT(j)), Y.add(V, mulT(W1, j))), (V, S, natT(j)))
            note('isOT V + W1*j', isOT(Y.add(V, mulT(W1, j))), (V, S, natT(j)))
        for t0 in Ts:
            if not lt(V, t0): continue
            t = t0
            for k in range(JMAX + 1):
                note('CL fsD(s,k) < t_k', lt(fsD(s, natT(k)), t), (V, S, t0, natT(k)))
                t = shf(V, s1, t)
                note('t_k standard', isOT(t), (V, S, t0, natT(k)))
                note('CL fsD(s,k) < t_{k+1}', lt(fsD(s, natT(k)), t), (V, S, t0, natT(k)))
for k_, v_ in sorted(cnt.items()): print(v_, k_)
for k_, info in sorted(ex.items()): print('EX', k_, [tstr(t) for t in info])
