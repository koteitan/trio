"""c1-lit-untop: the chain of last children from an untopped c0 (2026-11-20), after C1UntopShape was found false.
C1 matrices (t = 2, q = P_0(x) != r, q not the last counted child of r, upg M (x-1) = none), T = M.take x,
c0 the last counted child of r in T, c0 not topped in T.
Chain: l_0 = c0, l_{i+1} = the last child of l_i in T, until a column without children in T.
  reach      : q - 1 is on the chain (and where: 'end' = the chain stops at q - 1)
  link       : for each link l_i -> l_{i+1} up to q - 1: its kind (bump child, counted, upgrade target and topped),
               whether it is the last counted child, and v_T(l_{i+1}) vs v_T(l_i)
  upg        : upg_M(q - 1) = q
  bottom     : v_T(q - 1) = qnS, and qnS vs v_T(p) for the parent p of q - 1 on the chain
  lit        : every component g of qnS at a level u <= V of r in T that is not a component of V is a component
               of o_T(l_i) at u for every l_i on the chain up to q - 1, of the argument of o_T(l_i) for every l_i
               above q - 1, and of X1 (C1LitU along the chain); separately: of the argument of o_T(c0)
  X1         : X1 has the summand o_T(c0)
  keep       : at a counted link p -> a of the chain with a = q - 1 or the last child of a a bump child: o_T(a) is a
               summand of the argument of o_T(p) (C1Keep)
  pathcol    : for a column a strictly between c0 and q - 1 on the path: if P_1(a) = r, its row 2, whether it upgrades to c0
               and v_T(a) = v_T(c0); otherwise whether P_1(a) is on the path and v_T(c0) < v_T(a)
  inv        : for a chain column a above q - 1: g is a component of the argument of o_T(a), or of v_T(a) if the last
               child of a is a bump child
  c0 step    : for the last counted child l1 of c0: o_T(l1) is a summand of the argument of o_T(c0); the trigger and the
               low part of the argument of o_T(l1) at the last step of c0; every component of o_T(l1) at every level
               u <= v_T(c0) is a component of the argument of o_T(c0)
usage: nice -n 15 python3 probe_untop_chain.py FAMILY.pkl [NPROC [OUT.pkl: the untopped C1 matrices]]"""
import sys, pickle, collections
D = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom'
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD', D]:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, comps, spa, sumN, succ
from vracopy import frames
import ytosk_eval as Y
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def summ_of(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out
def subs(t, acc):
    while t:
        acc.add(t[0]); subs(t[0], acc); subs(t[1], acc); t = t[2]
def cmpT(a, b): return '<' if lt(a, b) else ('=' if a == b else '>')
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
    if C.upg(x - 1) is not None: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    clT = CT.CL(r)
    if not clT: return cnt, ex
    c0 = clT[-1]
    if CT.e.topped(c0): return cnt, ex
    cnt['untopped c0'] += 1
    ex.setdefault('_untopped', []).append(M)
    l1 = CT.CL(c0)[-1] if CT.CL(c0) else None
    if l1 is not None:
        y0 = CT.o(c0)[1]; s0 = []; t = y0
        while t: s0.append((t[0], t[1], Z)); t = t[2]
        o1 = CT.o(l1); y1 = o1[1]
        hi = (succ(o1[0]), Z, Z); low0 = all(not lt(w, hi) for w in summ_of(y1))
        pre = sumN([CT.o(d) for d in CT.CL(c0)[:-1]]); acc = spa(CT.v(c0), pre)
        trig = lt(acc, y1) and lt((CT.v(c0), Z, Z), o1)
        cnt['c0 step: o_T(l1) a summand of the argument of o_T(c0) %s; trigger %s, low part of y_l1 = 0 %s' % (o1 in s0, trig, low0)] += 1
        U = {Z}; subs(CT.o(c0), U); subs(o1, U); ok = True
        for u in U:
            if lt(CT.v(c0), u): continue
            cy = comps(u, y0)
            if any(g not in cy for g in comps(u, o1)): ok = False
        cnt['c0 step: every component of o_T(l1) (all levels <= v_T(c0)) in the argument of o_T(c0) %s' % ok] += 1
    chain = [c0]
    while CT.ch(chain[-1]): chain.append(CT.ch(chain[-1])[-1])
    k = q - 1
    if k in chain:
        key = 'reach: q-1 at depth %d of a chain of length %d%s' % (chain.index(k), len(chain) - 1, ' (end)' if chain[-1] == k else '')
    else:
        key = 'reach: q-1 NOT on the chain'
    cnt[key] += 1; keep(ex, key, (len(M), ms(M), r, q, c0, chain))
    cnt['upg_M(q-1) = q: %s' % (C.upg(k) == q)] += 1
    if k not in chain: return cnt, ex
    path = chain[:chain.index(k) + 1]
    for a, b in zip(path, path[1:]):
        kind = 'bump' if M[b] == CT.e.bump(a) else ('counted' if CT.counted(a, b) else 'upg-topped')
        lk = 'link: %s, last counted %s, v(next) %s v(prev)' % (
            kind, bool(CT.CL(a)) and CT.CL(a)[-1] == b, cmpT(CT.v(b), CT.v(a)))
        cnt[lk] += 1; keep(ex, lk, (len(M), ms(M), r, q, c0, path))
    for pa, a in zip(path, path[1:]):
        if M[a] == CT.e.bump(pa): continue
        lastb = bool(CT.ch(a)) and M[CT.ch(a)[-1]] == CT.e.bump(a)
        if a == k or lastb:
            kk = 'keep: o_T(a) a summand of the argument of o_T(p) at a counted link p -> a with %s: %s' % (
                'a = q-1' if a == k else 'a bump last child', CT.o(a) in summ_of(CT.o(pa)[1]))
            cnt[kk] += 1; keep(ex, kk, (len(M), ms(M), r, q, c0, path))
    for a in path[1:-1]:
        p1 = CT.e.par(1, a); up = CT.upg(a)
        if p1 == r:
            kk = 'pathcol: P_1 = r, row 2 = %d, upg -> c0 %s, v_T(a) = v_T(c0) %s' % (M[a][2], up == c0, CT.v(a) == CT.v(c0))
        else:
            kk = 'pathcol: P_1 on the path %s, v_T(c0) < v_T(a) %s' % (p1 in path, lt(CT.v(c0), CT.v(a)))
        cnt[kk] += 1; keep(ex, kk, (len(M), ms(M), r, q, c0, path, a))
    p = path[-2]
    bk = 'bottom: v_T(q-1) = qnS %s, qnS %s v_T(p) (p = parent of q-1 on the chain)' % (
        CT.v(k) == Y.add(C.v(r), Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x]))),
        cmpT(Y.add(C.v(r), Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x]))), CT.v(p)))
    cnt[bk] += 1; keep(ex, bk, (len(M), ms(M), r, q, c0, path))
    V = C.v(r)
    fT, pT = frames(CT)
    UT = {u for u in pT[r] | {CT.v(r)} if not lt(V, u)}
    Sq = Y.add(V, Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])))
    X1 = spa(CT.v(r), sumN([CT.o(d) for d in CT.CL(r)]))
    summ = []; t = X1
    while t: summ.append((t[0], t[1], Z)); t = t[2]
    cnt['X1 has the summand o_T(c0): %s' % (CT.o(c0) in summ)] += 1
    for u in UT:
        cV = comps(u, V)
        for g in comps(u, Sq):
            if g in cV: cnt['lit: component of V'] += 1; continue
            bad = [l for l in path if g not in comps(u, CT.o(l))]
            badA = [l for l in path[:-1] if g not in comps(u, CT.o(l)[1])]
            cnt['lit: in the argument of o_T(c0) %s' % (g in comps(u, CT.o(c0)[1]))] += 1
            for a in path[:-1]:
                lastb = M[CT.ch(a)[-1]] == CT.e.bump(a)
                where = comps(u, CT.v(a)) if lastb else comps(u, CT.o(a)[1])
                kk = 'inv: g in the %s of o_T(a) for a chain column a above q-1 %s' % ('subscript (last child bump)' if lastb else 'argument', g in where)
                cnt[kk] += 1
                if g not in where: keep(ex, kk, (len(M), ms(M), r, q, c0, path, a))
            lk = 'lit: in o_T of every chain column %s, in the argument of every chain column above q-1 %s, in X1 %s' % (
                not bad, not badA, g in comps(u, X1))
            cnt[lk] += 1
            if bad: keep(ex, lk, (len(M), ms(M), r, q, c0, path, bad))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}; unt = []
    for M in batch:
        c, e = measure(M); tot.update(c)
        unt += e.pop('_untopped', [])
        for kk, v in e.items(): keep(exs, kk, v)
    exs['_untopped'] = unt
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        unt = []
        for c, e in pool.imap_unordered(work, [data[i:i + 200] for i in range(0, len(data), 200)]):
            tot.update(c); unt += e.pop('_untopped')
            for kk, v in e.items(): keep(best, kk, v)
    if len(sys.argv) > 3: pickle.dump(unt, open(sys.argv[3], 'wb'))
    print('matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
    print('exit=0')
