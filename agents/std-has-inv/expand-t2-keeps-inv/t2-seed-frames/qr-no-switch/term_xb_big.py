"""Random test of the term claim of term_xb.py with larger terms: y, B', y' of size <= N (N = 8, 9), s of size <= NS.
For a random (s, y) with psi_s(y) standard, B' and y' are drawn from the terms below y; half of the B' are built as
(high part of y) + (random low term), the case in which the two sides share the high part.
usage: term_xb_big.py N NS seed pairs"""
import sys, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude/lb')
from terms import *
N = int(sys.argv[1]); NS = int(sys.argv[2]); seed = int(sys.argv[3]); pairs = int(sys.argv[4])
random.seed(seed)
terms, allt = gen(N)
ts = [t for n in range(N + 1) for t in terms[n]]
ss = [t for n in range(NS + 1) for t in terms[n]]
def H(s, y):
    t = Y.cut(Y.add(s, ONE), y); return Y.add(t, Y.sub((s, y, Z), (s, t, Z)))
cnt = bad1 = bad2 = same = 0; ex = []
for _ in range(pairs):
    s = random.choice(ss); y = random.choice(ts)
    if y == Z or not isOT((s, y, Z)): continue
    Hy = H(s, y); hi = Y.cut(Y.add(s, ONE), y)
    for _ in range(300):
        y2 = random.choice(ts)
        if not lt(y2, y) or not isOT((s, y2, Z)): continue
        if random.random() < 0.5:
            B = Y.add(hi, random.choice(ts))
            if not isOT(B): continue
        else:
            B = random.choice(ts)
        if not lt(B, y): continue
        cnt += 1
        if Y.cut(Y.add(s, ONE), B) == hi and hi != Z: same += 1
        if not le(H(s, y2), Hy): bad2 += 1
        X = Y.add(B, (s, y2, Z))
        if not lt(X, Hy):
            bad1 += 1
            if len(ex) < 10: ex.append(('XB', 's', tstr(s), 'y', tstr(y), 'y2', tstr(y2), 'B', tstr(B), 'X', tstr(X), 'H', tstr(Hy)))
print('N', N, 'NS', NS, 'seed', seed, 'terms', len(ts), 'tested', cnt, 'same nonzero high part', same, 'X<B fails', bad1, 'H mono fails', bad2)
for e in ex: print(e)
