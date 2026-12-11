"""c1-lev-t (2026-12-11): the frame of r behind X1 <| Y (case C1).  CL(r) = Lc ++ [c0] (the same in M and T = M.take x),
B = spArg(V, 0, sum of o over Lc), o_T(c0) = psi_s'(y'), o_M(c0) = psi_s(y).
Counted: whether the earlier counted children keep their o (o_T(d) = o_M(d) for d in Lc), whether the step at c0 triggers
(B < y and psi_V(0) < o(c0)) in T and in M, whether o_T(c0) <|= o_M(c0) (exact LhdE of tools/lhd_exact.py), s' = s,
and whether the step agrees with lhdE_step_nn' (no trigger in T nor in M: X1 = B (+) o_T(c0), Y = B (+) o_M(c0)).
usage: nice -n 15 python3 probe_x1frame.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, spa, sumN
import lhd_exact as LE
import ytosk_eval as Y
T = Y.tstr
SROT = [tuple(c) for c in SRO]


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    if not M < SROT: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if clM and clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    cnt['C1 matrices'] += 1
    if not clM:
        cnt['CL(r) = []'] += 1; return cnt, ex
    V = C.v(r); Lc = clM[:-1]; c0 = clM[-1]
    same = all(CT.o(d) == C.o(d) for d in Lc)
    cnt['earlier counted children keep o: %s' % same] += 1
    B = spa(V, sumN([C.o(d) for d in Lc]))
    oT = CT.o(c0); oM = C.o(c0)
    psV = (V, Z, Z)
    tT = lt(B, oT[1]) and lt(psV, oT); tM = lt(B, oM[1]) and lt(psV, oM)
    rel = 'equal' if oT == oM else ('<|' if LE.lhd(oT, oM) else 'neither')
    key = 'trigger T %s, M %s; o_T(c0) vs o_M(c0): %s; s\'=s %s; y\'=0 %s' % (tT, tM, rel, oT[0] == oM[0], oT[1] == Z)
    cnt[key] += 1
    if tT or tM or rel == 'neither':
        ex.append((len(M), str(M), key, T(B), T(oT), T(oM)))
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = []
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(c); exs.extend(e)
    for k, v in sorted(tot.items()): print(v, k)
    exs.sort(key=lambda e: (e[0], e[1]))
    for e in exs[:12]: print('EX', e)
