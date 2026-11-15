import sys, re
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le
from lhd_exact import lhd, comps
import ytosk_eval as Y, invd, pv2
ts = Y.tstr
M = [tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)', sys.argv[1])]
C = Ctx(M); x = len(M) - 1; i = x - 1; k = C.upg(i)
p0 = C.e.par(0, i); p1 = C.e.par(1, i)
print('i', i, 'k', k, 'P0', p0, 'P1', p1)
V = C.v(p1); a = C.v(p0); W = C.bumpW(k)
print('V =', ts(V)); print('v(P0 i) =', ts(a)); print('W =', ts(W)); print('v(k)=', ts(C.v(k)))
print('summands of V below W:', [(ts(r), lhd(r, W)) for r in invd.summ(V) if lt(r, W)])
w = Y.add(V, ONE)
print('CS(V+1):', D.CS(w), ' WCS2:', pv2.WCS2(a, w))
for u in D.levels(a, w):
    print(' level', ts(u), 'comps w:', sorted(set(ts(g) for g in comps(u, w))), ' comps a:', sorted(set(ts(g) for g in comps(u, a))))
# P1 chain from P0(i) to P1(i)
q = p0
while q is not None and q != p1:
    print('  chain', q, M[q], 'v=', ts(C.v(q))); q = C.e.par(1, q)
