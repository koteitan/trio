"""c1-lev-t (2026-12-11): is X1 closed at every path level u <= V of r in M (case C1)?
X1 = t2X1 = spArg(v_T(r), 0, sum of o_T over CL_T(r)), T = M.take x.  closed(u): every h in comps u X1 is < X1.
Counted by whether u is also a level of r in T (where x1_closed proves it) or not.
usage: nice -n 15 python3 probe_x1cl.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, comps, spa, sumN
from vracopy import frames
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
    V = C.v(r)
    fM, pM = frames(C); fT, pT = frames(CT)
    UT = pT[r] | {CT.v(r)}
    X1 = spa(CT.v(r), sumN([CT.o(d) for d in CT.CL(r)]))
    for u in pM[r]:
        if lt(V, u): continue
        tag = 'T-level' if u in UT else 'not a T-level'
        bad = [h for h in comps(u, X1) if not lt(h, X1)]
        cnt['M path level u <= V, %s: X1 closed at u %s' % (tag, not bad)] += 1
        if tag != 'T-level' or bad:
            ex.append((len(M), str(M), T(u), T(X1), T(V), [T(h) for h in bad]))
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
    exs.sort()
    for e in exs[:20]: print('EX', e)
