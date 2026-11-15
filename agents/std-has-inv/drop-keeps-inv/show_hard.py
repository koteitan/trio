"""Print small instances of HardArg / VSmallNew with their terms. usage: python3 show_hard.py SET [maxlen] [field]"""
import sys, collections
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, isOT, spa, sumN
from lhd_exact import lhd, lhdE, comps
import ytosk_eval as Y
import invd, pv2, json
ts = Y.tstr; Om = D.Om; hi = D.hi; H = D.H
def show(M, field):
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
        oc, oc1 = C.o(cs), T.o(cs); vc, vc1 = C.v(cs), T.v(cs)
        def trig(s, y): return lt(B, y) and lt(Om(vi), (s, y, Z))
        if field == 'hard' and oc and oc1 and oc[2] == Z and oc1[2] == Z and oc[0] == oc1[0]:
            s, y, y1 = oc[0], oc[1], oc1[1]
            if lt(vi, s) and trig(s, y1) and trig(s, y) and lt(hi(s, y1), hi(s, y)):
                print(invd.ms(M)); print('  i=%d cs=%d Lc=%s CLM(i)=%s CLT(cs)=%s CLM(cs)=%s' % (i, cs, Lc, C.CL(i), T.CL(cs), C.CL(cs)))
                print('  v(i)=%s  B=%s  s=%s' % (ts(vi), ts(B), ts(s)))
                print('  y =%s\n  y\'=%s\n  H(s,y\')=%s' % (ts(y), ts(y1), ts(H(s, y1))))
                print('  comps(v i, y\')=%s' % [ts(g) for g in comps(vi, y1)]); k += 1
        if field == 'vst' and vc1 != vc:
            cv = comps(vi, vc1)
            if cv:
                print(invd.ms(M)); print('  i=%d cs=%d Lc=%s P1(cs)=%s upgM(cs)=%s e=%s' % (i, cs, Lc, C.e.par(1, cs), C.upg(cs), M[cs]))
                print('  v(i)=%s  B=%s' % (ts(vi), ts(B)))
                print('  v(cs)=%s\n  v\'(cs)=%s' % (ts(vc), ts(vc1)))
                print('  comps(v i, v\'cs)=%s' % [ts(g) for g in cv]); k += 1
    return k
if __name__ == '__main__':
    sets = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    f = [f for f in sets if f.split('/')[-1][:-4] == sys.argv[1]][0]
    maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    field = sys.argv[3] if len(sys.argv) > 3 else 'hard'
    data = sorted((m for m in pv2.load(f) if len(m) <= maxlen), key=lambda m: (len(m), [tuple(c) for c in m]))
    n = 0
    for m in data:
        n += show(m, field)
        if n >= 12: break
