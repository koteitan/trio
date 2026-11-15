"""Term brute force (2026-11-15): the consumer of QRNoSwitch needs X <= B, where
  B = step V B' (psi_s(y))   (state of r in M before x),   X = step V B' (psi_s(y'))   (state of r in M.take x).
Claim tested:  B' < y  (M triggers at c, any V with Omega_V < psi_s(y)),  y' < y,  psi_s(y), psi_s(y'), B' standard
  ==>  B' + psi_s(y') < H(s, y)        (the case "M triggers, T does not")
and            H(s, y') <= H(s, y)     (the case "both trigger").
usage: term_xb.py N NS   (B', y, y' of size <= N, s of size <= NS)"""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude/lb')
from terms import *
N = int(sys.argv[1]); NS = int(sys.argv[2])
terms, allt = gen(N)
ts = [t for n in range(N + 1) for t in terms[n]]
ss = [t for n in range(NS + 1) for t in terms[n]]
def H(s, y):
    t = Y.cut(Y.add(s, ONE), y); return Y.add(t, Y.sub((s, y, Z), (s, t, Z)))
cnt = 0; bad1 = bad2 = 0; ex = []
for s in ss:
    ys = [y for y in ts if isOT((s, y, Z))]
    for y in ys:
        Hy = H(s, y)
        for y2 in ys:
            if not lt(y2, y): continue
            if not le(H(s, y2), Hy):
                bad2 += 1
                if len(ex) < 5: ex.append(('Hmono', tstr(s), tstr(y), tstr(y2)))
            p2 = (s, y2, Z)
            for B in ts:
                if not lt(B, y): continue
                cnt += 1
                X = Y.add(B, p2)
                if not lt(X, Hy):
                    bad1 += 1
                    if len(ex) < 10: ex.append(('XB', 's', tstr(s), 'y', tstr(y), 'y2', tstr(y2), 'B', tstr(B), 'X', tstr(X), 'H', tstr(Hy)))
print('N', N, 'NS', NS, 'terms', len(ts), 'subscripts', len(ss), 'triples', cnt, 'X<B fails', bad1, 'H mono fails', bad2)
for e in ex: print(e)
