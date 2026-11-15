"""Dump the last-column frame of one matrix: values, D, seed, and the instances of the live fields.
usage: python3 dump.py '(0,0,0)(1,1,1)...'"""
import sys, re
for p in ['/home/koteitan/proofs/trio/tmp/wf/WfExQ', '/home/koteitan/proofs/trio/tmp/wf/WfInvX',
          '/home/koteitan/proofs/trio/tools', '/home/koteitan/proofs/trio/tmp/wf/WfReM',
          '/home/koteitan/proofs/trio/tmp/codex', '/home/koteitan/proofs/trio/tmp/t0/probes']:
    if p not in sys.path: sys.path.append(p)
import audit as A
from audit import ctx
import audit3 as A3
from probe_inv3_prefix import (Z, ONE, lt, le, fs, fsD, summ, ohole, holelev, cof, split, succ, last, isSucc, spa, sumN)
import ytosk_eval as Y
from probe_leafg import cpairs
ts = Y.tstr
M = [tuple(map(int, m)) for m in re.findall(r'\((\d+),(\d+),(\d+)\)', sys.argv[1])]
C = ctx(M); x = len(M) - 1
T = ctx(M[:x])
D = A._dep(C, x)
r = C.e.par(1, x); q0 = C.e.par(0, x)
print('x', x, 'r', r, 'q', q0)
for i in range(len(M)):
    print(i, M[i], 'P0', C.e.par(0, i), 'P1', C.e.par(1, i), 'upg', C.upg(i), 'CL', C.CL(i),
          'D:' + ('o' if (True, i) in D else '-') + ('v' if (False, i) in D else '-'))
    print('     v =', ts(C.v(i)), '   o =', ts(C.o(i)))
    if i < x: print('     v\'=', ts(T.v(i)), '   o\'=', ts(T.o(i)))
if r is not None:
    Aor = C.o(r); seed = T.o(r); mu = Aor[0]
    print('A = o(r) =', ts(Aor), ' mu =', ts(mu), ' seed =', ts(seed))
    for i in range(x):
        if (False, i) in D:
            k = C.upg(i)
            if k is not None:
                W = last(C.v(k))
                if ohole(W) and holelev(W) == mu:
                    for t in summ(C.vOpt1(i)):
                        if lt(t, W): print('AUS i', i, 'k', k, 't', ts(t), 'W', ts(W), 'W[seed]', ts(fsD(W, seed)), lt(t, fsD(W, seed)))
            if C.e12(i):
                W = C.bumpW(i)
                if ohole(W) and holelev(W) == mu:
                    for t in summ(C.vOpt1(i)):
                        if lt(t, W): print('ADS i', i, 't', ts(t), 'W', ts(W), 'W[seed]', ts(fsD(W, seed)), lt(t, fsD(W, seed)), 'bad', A3.bad_shape(C, i), W == Aor)
    for c in range(x):
        if (True, c) not in D: continue
        o = C.o(c)
        if o == Z: continue
        s, y, _ = o; l = last(y)
        if not (l and l[1] == Z and not isSucc(l[0]) and ohole(l[0]) and holelev(y) == mu and split(y, (succ(s), Z, Z))[1] == Z): continue
        a = l[0]
        print('TPL c', c, 's', ts(s), 'a', ts(a), 'a[seed]', ts(fsD(a, seed)), 'a[0]', ts(fsD(a, Z)), 'a[1]', ts(fsD(a, ONE)), lt(s, fsD(a, seed)))
for i in range(len(M)):
    vi = C.v(i); cl = C.CL(i)
    for idx, c in enumerate(cl):
        o = C.o(c)
        if not o or o[2] != Z: continue
        s, y, _ = o
        B = spa(vi, sumN([C.o(d) for d in cl[:idx]]))
        if B == Z or not lt(B, y) or not lt((vi, Z, Z), (s, y, Z)): continue
        if split(y, (succ(s), Z, Z))[1] != Z or not ohole(y): continue
        for (t1, k) in cpairs(B, y):
            if t1 == s and not isSucc(k) and ohole(k) and lt(s, k):
                print('LEAF i', i, 'c', c, 'B', ts(B), 'y', ts(y), 's', ts(s), 'k', ts(k), 'eta', ts((holelev(y), ONE, Z)))
