"""c2-last-frame: are the components of W (qnS = V + W) literal components of the state before q in N = M[n]?
(2026-11-19; the C1 analogue is C1Lit.)  C2 matrices (q = P_0(x) != r, q not the last counted child of r,
upg M (x - 1) != none), n = 2, 3.  B_N = the state of r before q in N (CL_N(r) = CL_M(r) ++ [q]).  Per level u <= V
of r in N and component g of W at u: 'lit B' (g is a component of B_N at u), 'lit V', 'le B' (only g <= B_N),
'NONE'; and whether the frame of q in N rewrites.  Also per level: 'closed' (every component of B_N at u is <= B_N),
and per pair: whether W is a subterm of v_N(c0) (c0 the last counted child of r in M) and whether c0 is topped in M.  Also: which column upgrades to q in N, and whether v_N(q) = qnS.
usage: nice -n 15 python3 probe_c2lit.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, sumN
from vracopy import frames
import trio, ytosk_eval as Y
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SROT: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if clM and clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is None: return cnt, ex
    cnt['C2 matrices'] += 1
    V = C.v(r)
    W = Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x]))
    Sq = Y.add(V, W)
    for n in (2, 3):
        N = trio.expand(M, n); CN = Ctx(N)
        if not CN.ok: continue
        fN, pN = frames(CN)
        cl = CN.CL(r)
        if cl != clM + [q]: cnt['shape differs'] += 1; continue
        B = CN.pre(r, clM)
        s, y, _ = CN.o(q)
        cnt['v_N(q) = qnS: %s' % (s == Sq)] += 1
        srcs = [k for k in range(len(N)) if CN.upg(k) == q]
        cnt['upgrade sources of q in N: %s' % ('none' if not srcs else ('q-1' if srcs == [q - 1] else 'other'))] += 1
        trig = lt(B, y) and lt((V, Z, Z), (s, y, Z))
        UN = [u for u in pN[r] | {CN.v(r)} if not lt(V, u)]
        c0 = clM[-1] if clM else None
        if c0 is not None:
            st = set(); stack = [CN.v(c0)]
            while stack:
                t = stack.pop()
                while t:
                    st.add((t[0], t[1], Z)); st.add(t); stack.append(t[0]); stack.append(t[1]); t = t[2]
            cnt['W in v_N(c0): %s, c0 topped in M: %s' % (W in st, C.e.topped(c0))] += 1
        for u in UN:
            cB, cV = comps(u, B), comps(u, V)
            key = 'B_N closed at u: %s' % all(le(g, B) for g in cB); cnt[key] += 1; keep(ex, key, (len(M), ms(M), n, 'u', Y.tstr(u)))
            for g in comps(u, W):
                k = 'lit B' if g in cB else ('lit V' if g in cV else ('le B' if le(g, B) else 'NONE'))
                key = 'trig %s: %s' % (trig, k); cnt[key] += 1; keep(ex, key, (len(M), ms(M), n, 'u', Y.tstr(u), 'g', Y.tstr(g)))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items(): keep(exs, kk, v)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
