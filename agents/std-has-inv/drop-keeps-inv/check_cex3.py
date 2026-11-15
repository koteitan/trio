"""drop-keeps-inv/hard-gap: the term form of HardArgI is false also when the subscript at the first difference grows
and the new subscript is lhdE the old one.  a = 0, s = 1, y' = psi_2(psi_0(psi_2(Om_1))), y = Om_3.
Prints every premise of the term form, the relation of the first differing summands, and the bad component."""
import sys
R = '/home/koteitan/proofs/trio'
for p in [R + '/tmp/claude/lb', R + '/tools']: sys.path.insert(0, p)
import terms as TM
import probe_dropres as D
from lhd_exact import lhd, lhdE, comps, lt, le, Z
from probe_inv3_prefix import split, succ
isOT = TM.isOT; ts = TM.tstr; Om = D.Om; H = D.H
ONE = (Z, Z, Z); TWO = (Z, Z, ONE); THREE = (Z, Z, TWO)
a, s = Z, ONE
Om1 = (ONE, Z, Z)
g = (TWO, Om1, Z)                 # psi_2(Om_1)
b1 = (Z, g, Z)                    # b' = psi_0(psi_2(Om_1))
y1 = (TWO, b1, Z); y = (THREE, Z, Z)   # y' = psi_2(b'),  y = Om_3
def hi(t): return split(t, Om(succ(s)))[0]
print("y' =", ts(y1), "  y =", ts(y), "  b' =", ts(b1))
print("psi_s(y') standard:", isOT((s, y1, Z)), "  psi_s(y) standard:", isOT((s, y, Z)))
print("psi_s(y') lhd psi_s(y):", lhd((s, y1, Z), (s, y, Z)))
print("old value psi_a(H s y) standard:", isOT((a, H(s, y), Z)))
print("hi(y') < hi(y):", lt(hi(y1), hi(y)), "  H s y' =", ts(H(s, y1)))
print("e' lhdE e:", lhdE(TWO, THREE), "  the summand of y' lhdE the summand of y:", lhdE(y1, y))
print("components of y' at the level a above H s y':", [ts(c) for c in comps(a, y1) if lt(H(s, y1), c)])
print("P + Om_{e'+1} =", ts((THREE, Z, Z)), "; the bad component is at most it:", le(g, (THREE, Z, Z)))
