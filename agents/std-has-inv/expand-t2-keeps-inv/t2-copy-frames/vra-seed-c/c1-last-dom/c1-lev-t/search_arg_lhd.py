"""c1-lev-t (2026-12-11): does `psi_s(y') <| psi_s(y)` (same subscript; the relation the drop lemma gives) give the
relation of the arguments?  Over all trees of at most N nodes (subscripts s of at most 3 nodes) with psi_s(y'),
psi_s(y) in standard form, y' < y, both arguments high (every summand at least Omega_{s+1}) and
Lhd z (psi_s y') (psi_s y) (exact, tools/lhd_exact.py), count the pairs where
  (a) Lhd z y' y fails,
  (b) the level-restricted form fails (only the levels u <= s of the definition of Lhd),
  (c) the closedness does not carry over: y is closed at some level u <= s (every component below y) and y' is not
      (u over the trees of at most 2 nodes).
usage: nice -n 15 python3 search_arg_lhd.py N"""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/tools')
import lhd_exact as LE
from lhd_exact import lt, comps, Z
N = int(sys.argv[1])


def trees(n):
    if n == 0: return [Z]
    out = []
    for a in range(n):
        for b in range(n - a):
            c = n - 1 - a - b
            for x in TR[a]:
                for y in TR[b]:
                    for w in TR[c]: out.append((x, y, w))
    return out


TR = {}
for n in range(N + 1): TR[n] = trees(n)


def isOT(t):
    if not t: return True
    a, b, c = t
    if not (isOT(a) and isOT(b) and isOT(c)): return False
    if c and lt((a, b, Z), (c[0], c[1], Z)): return False
    return all(lt(g, b) for g in comps(a, b))


def app(a, y): return y if not a else (a[0], a[1], app(a[2], y))


def high(t, s):
    om = (app(s, (Z, Z, Z)), Z, Z)
    while t:
        if lt((t[0], t[1], Z), om): return False
        t = t[2]
    return True


def lhd_le(b, a, s):
    if not lt(b, a): return False
    us = set(); LE.indices(b, us); us.add(Z)
    I = (LE.succ(b), (a, True))
    for u in us:
        if lt(s, u): continue
        g = LE.tmax(comps(u, b))
        if g and LE.ex_K(u, g)(I): return False
    return True


def closed(t, u): return all(lt(g, t) for g in comps(u, t))


allt = [t for n in range(N + 1) for t in TR[n] if isOT(t)]
levels = [t for n in range(3) for t in TR[n]]
subs = [t for n in range(min(N, 3) + 1) for t in TR[n] if isOT(t)]
print('standard trees of at most %d nodes: %d' % (N, len(allt)))
pairs = 0; fa = []; fb = []; fc = []
for s in subs:
    good = [y for y in allt if y and isOT((s, y, Z)) and high(y, s)]
    for yp in good:
        for y in good:
            if not lt(yp, y) or not LE.lhd((s, yp, Z), (s, y, Z)): continue
            pairs += 1
            if not LE.lhd(yp, y): fa.append((s, yp, y))
            if not lhd_le(yp, y, s): fb.append((s, yp, y))
            for u in levels:
                if not lt(s, u) and closed(y, u) and not closed(yp, u):
                    fc.append((s, u, yp, y)); break
T = LE.__dict__.get('tstr', str)
print('pairs with Lhd z (psi_s y\') (psi_s y), high standard arguments:', pairs)
print('(a) Lhd z y\' y fails:', len(fa))
print('(b) level-restricted (u <= s) form fails:', len(fb))
print('(c) closedness at some u <= s does not carry from y to y\':', len(fc))
for name, l in (('(a)', fa), ('(b)', fb), ('(c)', fc)):
    for e in sorted(l, key=lambda e: len(str(e)))[:2]: print('EX', name, e)
