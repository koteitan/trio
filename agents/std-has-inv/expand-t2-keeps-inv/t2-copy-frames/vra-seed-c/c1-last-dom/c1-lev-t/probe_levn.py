"""c1-lev-t (2026-12-11): the levels of r in N = M[n] (n = 2, 3) that are not levels of r in T = M.take x, case C1.
For each level u <= V of r in N (UN) and each component g of s' = qnS at u, the conclusion of QVRAt at the frame of q:
  om: g <= Omega_{s'};  st: g <= X1;  stOm: u != V and g <= X1 + Omega_{s'};  vd: g <= d for a component d of V at u.
Counted separately for u a level of r in T (UT) and u not in UT.  Also: T2VRACDomT at the levels of r in M (UM).
usage: nice -n 15 python3 probe_levn.py SET.pkl [NPROC]"""
import sys, os, pickle, collections, json
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, spa, sumN
from vracopy import frames
import trio, ytosk_eval as Y
T = Y.tstr
SROT = [tuple(c) for c in SRO]


def classify(u, g, V, X1, s):
    out = []
    if le(g, (s, Z, Z)): out.append('om')
    if le(g, X1): out.append('st')
    if u != V and le(g, Y.add(X1, (s, Z, Z))): out.append('stOm')
    if any(le(g, d) for d in comps(u, V)): out.append('vd')
    return out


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
    UM = {u for u in pM[r] | {V} if not lt(V, u)}
    UT = {u for u in pT[r] | {CT.v(r)} if not lt(V, u)}
    s = Y.add(V, Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])))
    X1 = spa(CT.v(r), sumN([CT.o(d) for d in CT.CL(r)]))
    for u in UM:
        for g in comps(u, s):
            k = classify(u, g, V, X1, s)
            cnt['DomT(M-level) ' + ('ok' if ('om' in k or 'st' in k or 'vd' in k) else 'FAIL')] += 1
    for n in (2, 3):
        N = trio.expand(M, n); CN = Ctx(N)
        if not CN.ok: cnt['N not ok'] += 1; continue
        fN, pN = frames(CN)
        UN = {u for u in pN[r] | {CN.v(r)} if not lt(V, u)}
        for u in UN:
            tag = 'T-level' if u in UT else 'N-only level'
            cnt['%s n=%d' % (tag, n)] += 1
            if tag == 'N-only level':
                cnt['N-only: >= some T-level %s' % any(not lt(u, w) for w in UT)] += 1
                cnt['N-only: is M-level %s' % (u in UM)] += 1
            for g in comps(u, s):
                k = classify(u, g, V, X1, s)
                ok = 'om' in k or 'st' in k or 'stOm' in k or 'vd' in k
                cnt['%s comp: QVRAt %s, %s' % (tag, 'ok' if ok else 'FAIL', '+'.join(k) or '-')] += 1
                if tag == 'N-only level' or not ok:
                    ex.append((len(M), trio.mstr(M) if hasattr(trio, 'mstr') else str(M), n, T(u), T(g), T(X1), T(s), T(V), k))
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
    for e in exs[:30]: print('EX', e)
