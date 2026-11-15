"""Base lemmas for the successor type (t = 0), term-level tests (2026-11-15).
L1s: v, pre, s, Y OT; a = psi_s(Y+1), m = psi_s(Y) OT; psi_v(step(v,pre,a)) OT:
     fsD(step(v, pre, a), k) <= spArg(v, pre, m*(k+1))      [k = 0..2]
     and the upper bound  spArg(v, pre, m*(k+1)) <= step(v, pre, a)
L2s: B, s, Y OT; X = B ++ psi_s(Y+1) OT, X' = B ++ m*(k+1):
     fsD(omega X, k) <= omega X' <= omega X
usage: python3 test_succ.py NY NV NP"""
import sys, collections
from terms import *
NY, NV, NP = map(int, sys.argv[1:4])
terms, allt = gen(max(NY, NV, NP))
def upto(n): return [t for k in range(n + 1) for t in terms[k]]
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def mulT(t, n): return Z if n == 0 else app(t, mulT(t, n - 1))
cnt = collections.Counter(); ex = {}
def note(key, ok, info):
    cnt['%s=%s' % (key, ok)] += 1
    if not ok and (key not in ex or sum(map(size, info)) < sum(map(size, ex[key]))): ex[key] = info
Ys = upto(NY); vs = upto(NV); pres = upto(NP)
for s in vs:
    for Yt in Ys:
        a = (s, app(Yt, ONE), Z); m = (s, Yt, Z)
        if not (isOT(a) and isOT(m)): continue
        for v in vs:
            for pre in pres:
                b = spArg(v, pre, a)
                if not isOT((v, b, Z)): continue
                trig = lt(pre, a[1]) and lt((v, Z, Z), a)
                for k in range(3):
                    b2 = spArg(v, pre, mulT(m, k + 1))
                    info = (v, pre, s, Yt, natT(k))
                    tag = 'L1s %s' % ('T' if trig else 'N')
                    note(tag + ' LB', le(fsD(b, natT(k)), b2), info)
                    note(tag + ' UB', le(b2, b), info)
        for B in pres:
            X = app(B, a)
            if not isOT(X): continue
            for k in range(3):
                X2 = app(B, mulT(m, k + 1))
                if not isOT(X2): cnt['L2s X2 not OT'] += 1; continue
                W, W2 = omega(X), omega(X2)
                info = (B, s, Yt, natT(k))
                note('L2s LB', le(fsD(W, natT(k)), W2), info)
                note('L2s UB', le(W2, W), info)
for k_, v_ in sorted(cnt.items()): print(v_, k_)
for k_, info in sorted(ex.items()): print('EX', k_, [tstr(t) for t in info])
