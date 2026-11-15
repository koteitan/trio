"""drop-keeps-inv/hard-gap: the term form of HardArgI is false also when the first differing top-level summands of y'
and y have the same subscript.  a = 0, s = 1, y' = psi_2(psi_0(psi_2(Om_1))), y = psi_2(Om_1).
Prints every premise of the term form and the bad component."""
import sys
R = '/home/koteitan/proofs/trio'
for p in [R + '/tmp/claude/lb', R + '/tools']: sys.path.insert(0, p)
import terms as TM
import probe_dropres as D
from lhd_exact import lhd, comps, lt, le, Z
from probe_inv3_prefix import split, succ
isOT = TM.isOT; ts = TM.tstr; Om = D.Om; H = D.H
ONE = (Z, Z, Z); TWO = (Z, Z, ONE)
a, s = Z, ONE
Om1 = (ONE, Z, Z)
g = (TWO, Om1, Z)                 # psi_2(Om_1)
b1 = (Z, g, Z)                    # b' = psi_0(psi_2(Om_1))
y1 = (TWO, b1, Z); y = g          # y' = psi_2(b'),  y = psi_2(Om_1)
def hi(t): return split(t, Om(succ(s)))[0]
print("y' =", ts(y1), "  y =", ts(y), "  b' =", ts(b1), "  b =", ts(Om1))
print("psi_s(y') standard:", isOT((s, y1, Z)), "  psi_s(y) standard:", isOT((s, y, Z)))
print("psi_s(y') lhd psi_s(y):", lhd((s, y1, Z), (s, y, Z)))
print("old value psi_a(H s y) standard:", isOT((a, H(s, y), Z)))
print("hi(y') < hi(y):", lt(hi(y1), hi(y)), "  H s y' =", ts(H(s, y1)))
print("components of y' at the level a above H s y':", [ts(c) for c in comps(a, y1) if lt(H(s, y1), c)])
print("components of b' at the level a in (b', b]:", [ts(c) for c in comps(a, b1) if lt(b1, c) and le(c, Om1)])
print("b' lhd b:", lhd(b1, Om1))
