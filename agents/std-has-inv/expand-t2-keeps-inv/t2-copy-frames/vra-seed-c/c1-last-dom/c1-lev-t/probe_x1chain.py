"""c1-lev-t (2026-12-11): the chain behind X1 <| Y (case C1).  Start at c = r.  At c, CL(c) = Lc ++ [c0] (in M and in
T = M.take x), B = spArg(v(c), 0, sum of o over Lc), o_T(c0) = psi_s'(y'), o_M(c0) = psi_s(y).  While the step at c0
triggers in T and in M (s' = s), the argument of c is H(s, y') in T and H(s, y) in M; if y', y are high (summands at
least Omega_{s+1}) these are y', y, the arguments of c0: go down to c = c0; if both are low (summands below
Omega_{s+1}), the arguments of c are o_T(c0), o_M(c0) (checked); with both kinds of summands (H_eq: the high part,
then psi_s(y)), whether the high parts agree in T and M and the arguments of c are high part + o(c0) (checked).  The chain ends at a frame where neither
step triggers (then the arguments of c are B (+) o_T(c0) and B (+) o_M(c0), lhdE_step_nn'), or at another case.
Counted per C1 matrix: chain length, end case, whether v_T = v_M and the earlier counted children keep o along the chain,
whether CL_T = CL_M, the highness at each TT frame, and at the end o_T(c0) vs o_M(c0) (equal / <| / neither).
usage: nice -n 15 python3 probe_x1chain.py SET.pkl [NPROC]"""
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


def app(a, y): return y if not a else (a[0], a[1], app(a[2], y))


def high(t, s):
    om = (app(s, (Z, Z, Z)), Z, Z)
    while t:
        if lt((t[0], t[1], Z), om): return False
        t = t[2]
    return True


def low(t, s):
    om = (app(s, (Z, Z, Z)), Z, Z)
    while t:
        if not lt((t[0], t[1], Z), om): return False
        t = t[2]
    return True


def hipart(t, s):
    om = (app(s, (Z, Z, Z)), Z, Z)
    if not t or lt((t[0], t[1], Z), om): return Z
    return (t[0], t[1], hipart(t[2], s))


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
    c = r; depth = 0; flags = collections.Counter(); end = None
    while True:
        cl = C.CL(c); clT = CT.CL(c)
        if cl != clT: flags['CL_T != CL_M on the chain'] += 1; end = 'CL differs'; break
        if CT.v(c) != C.v(c): flags['v_T != v_M on the chain'] += 1
        if not cl: end = 'CL = []'; break
        Lc = cl[:-1]; c0 = cl[-1]
        if not all(CT.o(d) == C.o(d) for d in Lc): flags['earlier o changed'] += 1
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in Lc]))
        oT = CT.o(c0); oM = C.o(c0); psV = (V, Z, Z)
        tT = lt(B, oT[1]) and lt(psV, oT); tM = lt(B, oM[1]) and lt(psV, oM)
        if tT and tM and oT[0] == oM[0]:
            hy = high(oM[1], oM[0]); hy2 = high(oT[1], oT[0])
            if hy and hy2: depth += 1; c = c0; continue
            lo = low(oM[1], oM[0]); lo2 = low(oT[1], oT[0])
            if lo and lo2:
                rel = 'equal' if oT == oM else ('<|' if LE.lhd(oT, oM) else 'neither')
                XT = spa(CT.v(c), sumN([CT.o(d) for d in clT])); XM = spa(V, sumN([C.o(d) for d in cl]))
                end = 'TT low, o_T(c0) vs o_M(c0): %s, arguments of c = o(c0): %s' % (rel, XT == oT and XM == oM)
            else:
                hT = hipart(oT[1], oT[0]); hM = hipart(oM[1], oM[0])
                rel = 'equal' if oT == oM else ('<|' if LE.lhd(oT, oM) else 'neither')
                XT = spa(CT.v(c), sumN([CT.o(d) for d in clT])); XM = spa(V, sumN([C.o(d) for d in cl]))
                end = ('TT mixed: high parts equal %s, o_T(c0) vs o_M(c0): %s, arguments of c = high part + o(c0): %s'
                       % (hT == hM, rel, XT == app(hT, oT) and XM == app(hM, oM)))
            break
        if not tT and not tM:
            rel = 'equal' if oT == oM else ('<|' if LE.lhd(oT, oM) else 'neither')
            end = 'NN, o_T(c0) vs o_M(c0): %s, y\'=0 %s, s\'=s %s' % (rel, oT[1] == Z, oT[0] == oM[0])
            break
        end = 'trigger T %s M %s, s\'=s %s' % (tT, tM, oT[0] == oM[0]); break
    cnt['chain end: %s' % end] += 1
    cnt['chain TT depth %d' % depth] += 1
    for k in flags: cnt[k] += 1
    if '<|' not in end or 'False' in end or flags:
        ex.append((len(M), str(M), end, depth, dict(flags)))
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
