"""c1-lev-t (2026-12-11): where the change of the drop starts in case C1.  x is a child of q (P_0(x) = q != r); is it the
bump child of q (col x = bump q = (e0(q)+1, e1(q), 1)), are rows 1 and 2 of q nonzero, and v_T(q) Lhd v_M(q) (T = M.take x)?
usage: nice -n 15 python3 probe_c1mech.py SET.pkl"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools','/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b','/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
import lhd_exact as LX
SROT=[tuple(c) for c in SRO]
cnt=collections.Counter()
data=pickle.load(open(sys.argv[1],'rb'))
print('set', sys.argv[1].split('/')[-1], 'matrices', len(data))
for M in data:
    M=[tuple(c) for c in M]
    if not M < SROT: continue
    x=len(M)-1
    if x<1 or M[x][2]==0: continue
    C=Ctx(M)
    if not C.ok: continue
    r=C.e.par(2,x); q=C.e.par(0,x)
    if r is None or q is None or q==r: continue
    cl=C.CL(r)
    if cl and cl[-1]==q: continue
    if C.upg(x-1) is not None: continue
    CT=Ctx(M[:x])
    bump = (M[q][0]+1, M[q][1], 1)
    vT,vM=CT.v(q),C.v(q)
    key='C1: x bump child of q %s, row1 q>0 %s, row2 q>0 %s, v_T(q)=v_M(q) %s, v_T(q) Lhd v_M(q) %s'%(
        None if bump is None else tuple(M[x])==tuple(bump), M[q][1]>0, M[q][2]>0, vT==vM, vT!=vM and LX.lhd(vT,vM))
    cnt[key]+=1
for k,v in sorted(cnt.items()): print(v,k)
