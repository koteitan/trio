"""Brute force of the term lemma behind V3ACpVVDom.lean (agent CpV).
For standard V < V', V <= a, u <= V:
  step : sub a V has a head subscript s0 > V  and  VDu(s0)  =>  VDu(a)
  red  : VDomUR(a)  =>  VDu(a)
VDu(a) := every g in comps u V' is <= Omega_{f a} or <= X or <= some d in comps u (f a)   (X = 0 here).
VDomUR(a): a* = descend V a, A = sub a* V, h = head A;  for every summand q of V' with q < h, u < lev h,
  not (lev h = V and q in summands V): every g in comps u q is <= Omega_{f a*} or <= some d in comps u (f a*).
usage: term_rec.py exh N      (all terms of size <= N)
       term_rec.py rnd N K    (K random structured triples from terms of size <= N)"""
import sys, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude/lb')
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b')
from terms import *
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
def shf(V, V2, s): return Y.add(V2, sh(V, V2, Y.sub(s, V)))
def summ(t):
    out = []
    while t != Z: out.append((t[0], t[1], Z)); t = t[2]
    return out
def descend(V, a):
    while True:
        A = Y.sub(a, V)
        if A and lt(V, A[0]): a = A[0]
        else: return a
def vdu(V, V2, a, u):
    fa = shf(V, V2, a); cfa = comps(u, fa)
    return all(le(g, (fa, Z, Z)) or any(le(g, d) for d in cfa) for g in comps(u, V2))
def vdur(V, V2, a, u):
    ast = descend(V, a); A = Y.sub(ast, V)
    if not A: return True
    h = (A[0], A[1], Z)
    if not lt(u, h[0]): return True
    fa = shf(V, V2, ast); cfa = comps(u, fa); sV = summ(V)
    for q in summ(V2):
        if not lt(q, h): continue
        if h[0] == V and q in sV: continue
        if not all(le(g, (fa, Z, Z)) or any(le(g, d) for d in cfa) for g in comps(u, q)): return False
    return True
def subs(t, acc):
    if t == Z: return
    acc.add(t[0]); subs(t[0], acc); subs(t[1], acc); subs(t[2], acc)
def check(V, V2, a, st):
    if not (lt(V, V2) and le(V, a)): return
    us = {Z}; subs(V2, us); subs(a, us); subs(V, us); us.add(V)
    for u in us:
        if not le(u, V): continue
        st['tested'] += 1
        A = Y.sub(a, V)
        r = vdu(V, V2, a, u)
        if A and lt(V, A[0]):
            st['step antecedent'] += 1
            if vdu(V, V2, A[0], u) and not r:
                st['STEP FAILS'] += 1; st.setdefault('ex step', (V, V2, a, u))
        if vdur(V, V2, a, u):
            st['residual holds'] += 1
            if not r:
                st['RED FAILS'] += 1; st.setdefault('ex red', (V, V2, a, u))
        else:
            st['residual fails'] += 1
            if r: st['residual fails but VDu holds'] += 1
if __name__ == '__main__':
    import collections
    mode, N = sys.argv[1], int(sys.argv[2])
    terms, allt = gen(N)
    print('terms of size <=', N, ':', len(allt), flush=True)
    st = collections.Counter()
    if mode == 'exh':
        for V in allt:
            for V2 in allt:
                if not lt(V, V2): continue
                for a in allt: check(V, V2, a, st)
    else:
        K = int(sys.argv[3]); random.seed(7)
        small = [t for t in allt if size(t) <= 4]
        for _ in range(K):
            V = random.choice(small if random.random() < 0.7 else allt)
            m = random.random()
            W = random.choice(allt); X = random.choice(allt)
            V2 = Y.add(V, W) if m < 0.6 else W
            a = Y.add(V, X) if random.random() < 0.6 else X
            if isOT(V2) and isOT(a): check(V, V2, a, st)
    for k, v in sorted(st.items(), key=lambda kv: str(kv[0])):
        if isinstance(v, tuple): print(k, [Y.tstr(t) for t in v])
        else: print(v, k)
