"""L1 (o-frame lower/upper bound), term-level test (2026-11-15).
Hyp: v, pre, a = psi_s(y), a' single, all OT; psi_v(spArg(v,pre,a)), psi_v(spArg(v,pre,a')) OT;
     pathOK(eta, a); not isSucc(y); fsD(a, eta) <= a' <= a.
Claim: b = spArg(v,pre,a), b' = spArg(v,pre,a'): fsD(b, eta) <= b' <= b, b != 0, not isSucc(b), pathOK(eta, b).
usage: python3 test_L1.py NA NV NP NA2 [random-count seed]
  exhaustive over a (size<=NA), v (size<=NV), pre (size<=NP), a' (size<=NA2), eta in ETAS."""
import sys, random, collections
from terms import *
NA, NV, NP, NA2 = map(int, sys.argv[1:5])
RND = int(sys.argv[5]) if len(sys.argv) > 5 else 0
terms, allt = gen(max(NA, NV, NP, NA2))
def upto(n): return [t for k in range(n + 1) for t in terms[k]]
singles = [t for t in upto(NA) if single(t)]
singles2 = sorted([t for t in upto(NA2) if single(t)], key=lambda t: 0)
ETAS = [natT(1), natT(2)] + [t for t in upto(3) if t != Z and t not in (natT(1), natT(2))]
cnt = collections.Counter(); ex = {}
def note(key, ok, info):
    cnt['%s=%s' % (key, ok)] += 1
    if not ok and (key not in ex or sum(map(size, info)) < sum(map(size, ex[key]))): ex[key] = info
def check(v, pre, a, a2, eta):
    b = spArg(v, pre, a)
    if not isOT((v, b, Z)): return
    b2 = spArg(v, pre, a2)
    if not isOT((v, b2, Z)): return
    trig = lambda c: lt(pre, c[1]) and lt((v, Z, Z), c)
    tag = '%s%s' % ('T' if trig(a) else 'N', 'T' if trig(a2) else 'N')
    info = (v, pre, a, a2, eta)
    note(tag + ' LB', le(fsD(b, eta), b2), info)
    if a[1] == Z and trig(a2): cnt[tag + ' UB skipped (y=0, new trig)'] += 1
    else: note(tag + ' UB', le(b2, b), info)
    note(tag + ' b!=0', b != Z, info)
    note(tag + ' b not succ', not isSucc(b), info)
    note(tag + ' pathOK b', pathOK(eta, b), info)
vs = upto(NV); pres = upto(NP)
if not RND:
    for a in singles:
        if isSucc(a[1]): continue
        for eta in ETAS:
            if not pathOK(eta, a): continue
            fa = fsD(a, eta)
            cands = [c for c in singles2 if le(fa, c) and le(c, a)]
            for v in vs:
                for pre in pres:
                    if not isOT((v, spArg(v, pre, a), Z)): continue
                    for a2 in cands: check(v, pre, a, a2, eta)
else:
    random.seed(int(sys.argv[6]) if len(sys.argv) > 6 else 1)
    big = upto(max(NA, NV, NP, NA2))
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
        for _ in range(40):
            v = random.choice(vs)
            # bias pre towards triggers: pre < y
            pre = random.choice(pres)
            if not isOT((v, spArg(v, pre, a), Z)): continue
            for a2 in cands: check(v, pre, a, a2, eta)
        n += 1
for k, v_ in sorted(cnt.items()): print(v_, k)
for k, info in sorted(ex.items()):
    print('EX', k, ' v=%s pre=%s a=%s a2=%s eta=%s' % tuple(tstr(t) for t in info))
