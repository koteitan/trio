"""c1-rules term test (2026-11-15): the frame rules C1RuleC, C1RuleB as statements about terms.
All terms standard. V < V1, sh = sh_{V,V1}, shf(t) = V1 + sh(t - V). a = psi_s(y) (old value of the chain child),
a2 = psi_{s2}(y2) (its value in the prefix), V < s2, a2 <= a, y not a successor, a != 1, premise P: fsD(a, k) <= sh^k(a2).
 TC-o  : V < v:  fsD(psi_v(step(v, pre, a)), k) <= sh^k(psi_v(step(v, pre, a2)))
 TC-arg: v = V:  fsD(step(V, pre, a), k)        <= sh^k(step(V, pre, a2))
 TB    : V <= A: fsD(A + w^(S + w^(K + a)), k)  <= shf^k(A + w^(S + w^(K + a2)))      (S = 1 + S0)
'strict' variants: premise and conclusion with < in place of <=.
Random sampling of terms up to size N.  usage: [NOSUCC=1] python3 test_rules.py N SAMPLES SEED"""
import sys, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude/lb')
from terms import *
import ytosk_eval as Y
import os
N, SAMPLES, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
NOSUCC = os.environ.get('NOSUCC', '0') == '1'   # drop the condition 'y not a successor, a != 1'
random.seed(SEED)
terms, allt = gen(N)
def upto(n): return [t for k in range(n + 1) for t in terms[k]]
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
def shf(V, V2, s): return Y.add(V2, sh(V, V2, Y.sub(s, V)))
def it(f, t, k):
    for _ in range(k): t = f(t)
    return t
cnt = collections.Counter(); ex = {}
def note(key, ok, info):
    cnt['%s=%s' % (key, ok)] += 1
    if not ok and (key not in ex or sum(map(size, info)) < sum(map(size, ex[key]))): ex[key] = info
small = upto(min(N, 3)); mid = upto(N)
singles = [t for t in mid if t != Z and t[2] == Z]
for _ in range(SAMPLES):
    V = random.choice(small); V1 = random.choice(mid)
    if not lt(V, V1): continue
    a = random.choice(singles); a2 = random.choice(singles)
    if not (lt(V, a2[0]) and le(a2, a)): continue
    if not NOSUCC and (isSucc(a[1]) or a == ONE): continue
    fo = lambda t: sh(V, V1, t); fv = lambda t: shf(V, V1, t)
    pre = random.choice(mid); v = random.choice(mid)
    for k in range(4):
        eta = natT(k)
        if not le(fsD(a, eta), it(fo, a2, k)): continue
        cnt['premise'] += 1
        strict = lt(fsD(a, eta), it(fo, a2, k))
        if strict:
            cnt['strict premise'] += 1
            if lt(V, v):
                O = Y.sp(v, pre, a); O2 = Y.sp(v, pre, a2)
                if isOT(O) and isOT(O2):
                    note('strict TC-o', lt(fsD(O, eta), it(fo, O2, k)), (V, V1, v, pre, a, a2, eta))
            O = Y.sp(V, pre, a); O2 = Y.sp(V, pre, a2)
            if isOT(O) and isOT(O2):
                note('strict TC-arg', lt(fsD(O[1], eta), it(fo, O2[1], k)), (V, V1, pre, a, a2, eta))
            A = v; S0 = pre
            for K in small[:6]:
                if le(V, A):
                    S = Y.add(ONE, S0)
                    old = Y.add(A, omega(Y.add(S, omega(Y.add(K, a)))))
                    new = Y.add(A, omega(Y.add(S, omega(Y.add(K, a2)))))
                    if isOT(old) and isOT(new):
                        note('strict TB', lt(fsD(old, eta), it(fv, new, k)), (V, V1, A, S0, K, a, a2, eta))
                        note('strict-premise TB (<=)', le(fsD(old, eta), it(fv, new, k)), (V, V1, A, S0, K, a, a2, eta))
        # TC-o
        if lt(V, v):
            O = Y.sp(v, pre, a); O2 = Y.sp(v, pre, a2)
            if isOT(O) and isOT(O2):
                note('TC-o', le(fsD(O, eta), it(fo, O2, k)), (V, V1, v, pre, a, a2, eta))
                note('TC-o (shf^k v = v)' if it(fv, v, k) == v else 'TC-o (shf^k v > v)',
                     le(fsD(O, eta), it(fo, O2, k)), (V, V1, v, pre, a, a2, eta))
        # TC-arg
        O = Y.sp(V, pre, a); O2 = Y.sp(V, pre, a2)
        if isOT(O) and isOT(O2):
            note('TC-arg', le(fsD(O[1], eta), it(fo, O2[1], k)), (V, V1, pre, a, a2, eta))
            note('TC-arg with pre fixed by sh' if fo(pre) == pre else 'TC-arg, sh moves pre',
                 le(fsD(O[1], eta), it(fo, O2[1], k)), (V, V1, pre, a, a2, eta))
        # TB
        A = v; S0 = pre; K = random.choice(small)
        if le(V, A):
            S = Y.add(ONE, S0)
            old = Y.add(A, omega(Y.add(S, omega(Y.add(K, a)))))
            new = Y.add(A, omega(Y.add(S, omega(Y.add(K, a2)))))
            if isOT(old) and isOT(new):
                note('TB', le(fsD(old, eta), it(fv, new, k)), (V, V1, A, S0, K, a, a2, eta))
for k_, v_ in sorted(cnt.items()): print(v_, k_)
for k_, info in sorted(ex.items()): print('EX', k_, [tstr(t) for t in info])
