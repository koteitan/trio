"""Show the hard instances of one matrix with their gap components. usage: python3 show_gap.py "(0,0,0)(1,1,1)..." """
import sys, re
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, spa, sumN, split, succ
from lhd_exact import comps
import ytosk_eval as Y, invd
ts = Y.tstr; Om = D.Om; hi = D.hi; H = D.H
M = [tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)', sys.argv[1])]
C = Ctx(M); T = Ctx(M[:-1]); x = len(M) - 1
for j in range(len(M)):
    print('%2d %s v=%s o=%s%s' % (j, M[j], ts(C.v(j)), ts(C.o(j)), '' if j == x or (T.v(j) == C.v(j) and T.o(j) == C.o(j)) else '   | v\'=%s o\'=%s' % (ts(T.v(j)), ts(T.o(j)))))
for i in range(x):
    cl = [d for d in T.ch(i) if T.counted(i, d)]
    if not cl: continue
    cs = cl[-1]; Lc = cl[:-1]; vi = C.v(i)
    oc, oc1 = C.o(cs), T.o(cs)
    if not (oc and oc1 and oc[2] == Z and oc1[2] == Z and oc[0] == oc1[0]): continue
    B = spa(vi, sumN([C.o(d) for d in Lc]))
    s, y, y1 = oc[0], oc[1], oc1[1]
    def trig(yy): return lt(B, yy) and lt(Om(vi), (s, yy, Z))
    if not (lt(vi, s) and trig(y1) and trig(y) and lt(hi(s, y1), hi(s, y))): continue
    G = comps(vi, y1); Gs = set(comps(s, y1)); old = (s, y, Z)
    gap = set(g for g in G if g not in Gs and lt(old, g) and g and lt(s, g[0]))
    print('HARD i=%d cs=%d a=%s s=%s B=%s' % (i, cs, ts(vi), ts(s), ts(B)))
    print('   y =%s\n   y\'=%s\n   H(s,y\')=%s' % (ts(y), ts(y1), ts(H(s, y1))))
    print('   gap:', [ts(g) for g in gap])
