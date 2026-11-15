"""drop-keeps-inv/hard-gap: the term form of HardArgI is false also for a component of a summand after the first
difference.  a = 0, s = 1, y' = Om_{Om_2} + Om_{e0} with e0 = psi_0(Om_{Om_2} + Om_{Om_1}), y = psi_{Om_2}(1).
The first differing summands are Om_{Om_2} (in y') and psi_{Om_2}(1) (in y); the bad component Om_{Om_2} + Om_{Om_1}
is a component of the subscript e0 of the second summand of y'.
Prints every premise of the term form, the relation of the first differing summands, and the bad component."""
import sys
R = '/home/koteitan/proofs/trio'
for p in [R + '/tmp/claude/lb', R + '/tools']: sys.path.insert(0, p)
import terms as TM
import probe_dropres as D
from lhd_exact import lhd, lhdE, comps, lt, le, Z
from probe_inv3_prefix import split, succ
isOT = TM.isOT; ts = TM.tstr; Om = D.Om; H = D.H
ONE = (Z, Z, Z); TWO = (Z, Z, ONE)
a, s = Z, ONE
Om1 = (ONE, Z, Z); Om2 = (TWO, Z, Z)
OO1 = (Om1, Z, Z); OO2 = (Om2, Z, Z)          # Om_{Om_1}, Om_{Om_2}
g = (Om2, Z, OO1)                              # Om_{Om_2} + Om_{Om_1}
e0 = (Z, g, Z)                                 # psi_0(g)
y1 = (Om2, Z, (e0, Z, Z))                      # Om_{Om_2} + Om_{e0}
y = (Om2, ONE, Z)                              # psi_{Om_2}(1)
X1 = OO2; X0 = y
def hi(t): return split(t, Om(succ(s)))[0]
print("y' =", ts(y1), "  y =", ts(y))
print("psi_s(y') standard:", isOT((s, y1, Z)), "  psi_s(y) standard:", isOT((s, y, Z)))
print("psi_s(y') lhd psi_s(y):", lhd((s, y1, Z), (s, y, Z)))
print("old value psi_a(H s y) standard:", isOT((a, H(s, y), Z)))
print("hi(y') < hi(y):", lt(hi(y1), hi(y)), "  H s y' =", ts(H(s, y1)))
print("the first differing summand of y' lhdE that of y:", lhdE(X1, X0), "  its components at the level a:", [ts(c) for c in comps(a, X1)])
print("components of y' at the level a above H s y':", [ts(c) for c in comps(a, y1) if lt(H(s, y1), c)])
print("P + psi_{e'}(b' + 1) =", ts(y), "; the bad component is at most it:", le(g, y))
