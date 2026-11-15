"""c1-rules (2026-11-15): the rule of the last counted child is false as a statement about terms.
Statement (FrameC of V3ALbBRuleC.lean, with v = V): V < V1, a = psi_s(y), a2 = psi_{s2}(y2) standard, V < s2,
a2 <= a, psi_V(step(V, pre, a)) and psi_V(step(V, pre, a2)) standard, fsD(a, k) < sh^k(a2)
   =>  fsD(step(V, pre, a), k) < sh^k(step(V, pre, a2)).
Search over a small hand-made family (V = 0, V1 = 1, pre = 0); prints the counterexamples, smallest first.
The last column says whether "(y = 0 and y2 = 0) or s2 = s" holds."""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude/lb')
from terms import *
import ytosk_eval as Y
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
def it(f, t, k):
    for _ in range(k): t = f(t)
    return t
TWO = app(ONE, ONE); W = (Z, ONE, Z)
V = Z; V1 = ONE; pre = Z; out = []
for s in [ONE, TWO, W, app(W, ONE), app(W, W)]:
    for mu in [W, app(W, W), (Z, TWO, Z), app(W, ONE), (Z, W, Z), Y.add(s, W), Y.add(s, (Z, TWO, Z))]:
        y = (mu, Z, Z); a = (s, y, Z)
        if not isOT(a): continue
        for s2 in [ONE, TWO, s]:
            for y2 in [Z, ONE]:
                a2 = (s2, y2, Z)
                if not (isOT(a2) and le(a2, a) and lt(V, s2)): continue
                for k in range(0, 5):
                    eta = natT(k); fo = lambda t: sh(V, V1, t)
                    if not lt(fsD(a, eta), it(fo, a2, k)): continue
                    O = Y.sp(V, pre, a); O2 = Y.sp(V, pre, a2)
                    if not (isOT(O) and isOT(O2)): continue
                    if not lt(fsD(O[1], eta), it(fo, O2[1], k)):
                        out.append((size(a) + size(a2), k, tstr(a), tstr(a2), tstr(fsD(O[1], eta)), tstr(it(fo, O2[1], k)),
                                    (y == Z and y2 == Z) or s2 == s))
out.sort()
print(len(out), 'counterexamples; (size, k, a, a2, fsD(old arg, k), sh^k(new arg), side condition)')
for c in out[:6]: print(c)
