"""c1-rules term test (2026-11-15): the rule of the last counted child with the premise for every k.
Premise PA: for all i = 0..KM: fsD(a, i) < sh^i(a2).   Claim: for all k = 0..KM:
  TC-arg: fsD(step(V, pre, a), k) < sh^k(step(V, pre, a2));  TC-o (V < v): the same on psi_v(step(v, pre, .)).
Part 1: the hand-made family of cex_term.py (V = 0, V1 = 1, pre = 0).  Part 2: random sampling up to size N.
usage: python3 test_allk.py N SAMPLES SEED"""
import sys, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude/lb')
from terms import *
import ytosk_eval as Y
N, SAMPLES, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); KM = 4
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
def it(f, t, k):
    for _ in range(k): t = f(t)
    return t
cnt = collections.Counter(); ex = {}
def note(key, ok, info):
    cnt['%s=%s' % (key, ok)] += 1
    if not ok and (key not in ex or sum(map(size, info)) < sum(map(size, ex[key]))): ex[key] = info
def run(tag, V, V1, v, pre, a, a2):
    if not (lt(V, V1) and lt(V, a2[0]) and le(a2, a)): return
    fo = lambda t: sh(V, V1, t)
    if not all(lt(fsD(a, natT(i)), it(fo, a2, i)) for i in range(KM + 1)): return
    cnt[tag + ' premise for all k'] += 1
    O = Y.sp(V, pre, a); O2 = Y.sp(V, pre, a2)
    if isOT(O) and isOT(O2):
        note(tag + ' TC-arg', all(lt(fsD(O[1], natT(k)), it(fo, O2[1], k)) for k in range(KM + 1)), (V, V1, pre, a, a2))
    if lt(V, v):
        O = Y.sp(v, pre, a); O2 = Y.sp(v, pre, a2)
        if isOT(O) and isOT(O2):
            note(tag + ' TC-o', all(lt(fsD(O, natT(k)), it(fo, O2, k)) for k in range(KM + 1)), (V, V1, v, pre, a, a2))
TWO = app(ONE, ONE); W = (Z, ONE, Z)
for s in [ONE, TWO, W, app(W, ONE), app(W, W)]:
    for mu in [W, app(W, W), (Z, TWO, Z), app(W, ONE), (Z, W, Z), Y.add(s, W), Y.add(s, (Z, TWO, Z))]:
        a = (s, (mu, Z, Z), Z)
        if not isOT(a): continue
        for s2 in [ONE, TWO, s]:
            for y2 in [Z, ONE]:
                a2 = (s2, y2, Z)
                if isOT(a2):
                    for v in [Z, ONE, W]: run('family', Z, ONE, v, Z, a, a2)
random.seed(SEED)
terms, allt = gen(N); mid = allt; small = [t for t in allt if size(t) <= 3]
singles = [t for t in mid if t != Z and t[2] == Z]
for _ in range(SAMPLES):
    run('random', random.choice(small), random.choice(mid), random.choice(mid), random.choice(mid),
        random.choice(singles), random.choice(singles))
for k_, v_ in sorted(cnt.items()): print(v_, k_)
for k_, info in sorted(ex.items()): print('EX', k_, [tstr(t) for t in info])
