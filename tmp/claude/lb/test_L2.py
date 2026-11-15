"""L2 (omega layer), term-level test (2026-11-15).
Hyp: S OT, a = psi_s(y) single OT, not isSucc(y), pathOK(eta, a), a' single OT, fsD(a, eta) <= a' <= a.
     X = add(S, a), X' = add(S, a').
Claim: W = omega(X), W' = omega(X'): W, W' OT singles; fsD(W, eta) <= W' <= W; arg of W not succ; pathOK(eta, W).
usage: python3 test_L2.py NA NS NA2 [random-count seed]"""
import sys, random, collections
from terms import *
NA, NS, NA2 = map(int, sys.argv[1:4])
RND = int(sys.argv[4]) if len(sys.argv) > 4 else 0
terms, allt = gen(max(NA, NS, NA2))
def upto(n): return [t for k in range(n + 1) for t in terms[k]]
singles = [t for t in upto(NA) if single(t)]
singles2 = [t for t in upto(NA2) if single(t)]
ETAS = [natT(1), natT(2)] + [t for t in upto(3) if t != Z and t not in (natT(1), natT(2))]
E0 = (Z, (ONE, Z, Z), Z)
cnt = collections.Counter(); ex = {}
def note(key, ok, info):
    cnt['%s=%s' % (key, ok)] += 1
    if not ok and (key not in ex or sum(map(size, info)) < sum(map(size, ex[key]))): ex[key] = info
def check(S, a, a2, eta):
    X = Y.add(S, a); X2 = Y.add(S, a2)
    W = omega(X); W2 = omega(X2)
    info = (S, a, a2, eta)
    tag = ('small' if lt(X, E0) else 'big') + ('/small' if lt(X2, E0) else '/big')
    note(tag + ' W OT single', isOT(W) and single(W), info)
    note(tag + ' W2 OT single', isOT(W2) and single(W2), info)
    note(tag + ' LB', le(fsD(W, eta), W2), info)
    note(tag + ' UB', le(W2, W), info)
    note(tag + ' arg W not succ', not isSucc(W[1]), info)
    note(tag + ' pathOK W', pathOK(eta, W), info)
Ss = upto(NS)
if not RND:
    for a in singles:
        if isSucc(a[1]): continue
        for eta in ETAS:
            if not pathOK(eta, a): continue
            fa = fsD(a, eta)
            cands = [c for c in singles2 if le(fa, c) and le(c, a)]
            for S in Ss:
                for a2 in cands: check(S, a, a2, eta)
else:
    random.seed(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
    etas = [t for t in upto(5) if t != Z]
    n = 0
    while n < RND:
        a = random.choice(singles)
        if isSucc(a[1]): continue
        eta = random.choice(etas)
        if not pathOK(eta, a): continue
        fa = fsD(a, eta)
        cands = [c for c in singles2 if le(fa, c) and le(c, a)]
        if len(cands) > 12: cands = random.sample(cands, 10) + [a]
        for _ in range(30):
            S = random.choice(Ss) if random.random() < 0.7 else Z
            for a2 in cands: check(S, a, a2, eta)
        n += 1
for k, v_ in sorted(cnt.items()): print(v_, k)
for k, info in sorted(ex.items()):
    print('EX', k, ' S=%s a=%s a2=%s eta=%s' % tuple(tstr(t) for t in info))
