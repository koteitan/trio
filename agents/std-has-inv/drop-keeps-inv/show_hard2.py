"""Print hard instances with v(i) != 0 or B != 0 (terms). usage: python3 show_hard2.py SET maxlen [n]"""
import sys, collections, json
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, isOT, spa, sumN, split, succ
from lhd_exact import lhd, lhdE, comps
import ytosk_eval as Y
import invd, pv2
ts = Y.tstr; Om = D.Om; hi = D.hi; H = D.H
def show(M):
    M = [tuple(c) for c in M]
    if not M < invd.SRO or len(M) < 2: return 0
    C = Ctx(M); T = Ctx(M[:-1]); x = len(M) - 1
    if not (C.ok and T.ok): return 0
    k = 0
    for i in range(x):
        cl = [d for d in T.ch(i) if T.counted(i, d)]
        if not cl: continue
        cs = cl[-1]; Lc = cl[:-1]; vi = C.v(i)
        B = spa(vi, sumN([C.o(d) for d in Lc]))
        oc, oc1 = C.o(cs), T.o(cs)
        def trig(s, y): return lt(B, y) and lt(Om(vi), (s, y, Z))
        if oc and oc1 and oc[2] == Z and oc1[2] == Z and oc[0] == oc1[0]:
            s, y, y1 = oc[0], oc[1], oc1[1]
            if lt(vi, s) and trig(s, y1) and trig(s, y) and lt(hi(s, y1), hi(s, y)) and vi != Z:
                cv = comps(vi, y1)
                if not any(g != Z for g in cv): continue
                print(invd.ms(M)); print('  i=%d cs=%d Lc=%s CLM(i)=%s CLT(cs)=%s CLM(cs)=%s' % (i, cs, Lc, C.CL(i), T.CL(cs), C.CL(cs)))
                print('  v(i)=%s  B=%s  s=%s' % (ts(vi), ts(B), ts(s)))
                print('  y =%s\n  y\'=%s\n  H(s,y\')=%s' % (ts(y), ts(y1), ts(H(s, y1))))
                print('  comps(v i, y\')=%s' % sorted(set(ts(g) for g in cv)))
                print('  comps(v i, y )=%s' % sorted(set(ts(g) for g in comps(vi, y)))); k += 1
    return k
if __name__ == '__main__':
    sets = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    f = [f for f in sets if f.split('/')[-1][:-4] == sys.argv[1]][0]
    maxlen = int(sys.argv[2]); N = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    data = sorted((m for m in pv2.load(f) if len(m) <= maxlen), key=lambda m: (len(m), [tuple(c) for c in m]))
    n = 0
    for m in data:
        n += show(m)
        if n >= N: break
