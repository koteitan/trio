"""c1-untop-path (2026-12-11): the jump path, after C1UntopLinks was found false (V3C1LinksCex.lean).
Case C1 with c0 not topped in T = M.take x (the filter of probe_untop_chain.py).
Jump path, from the bottom: e_0 = q - 1; from e != c0 with parent p = P_0(e) in T:
  - e a bump child of p, or a counted child of p: the next column is p;
  - otherwise e is an upgrade target and topped: the next column is e - 1 (jump).
Fields:
  jump      : at a jump, upg_T(e - 1) = e, e - 1 > p, e - 1 a leaf of T below p, v_T(e - 1) = v_T(e)
  stay      : every column of the jump path is a descendant of c0, and the path ends at c0
  sib       : at a link p -> e (not a jump): e is the last child of p, or all later siblings are upgrade targets and
              topped; for a counted e: e is the last counted child of p; for a bump e: p is topped
  keep      : at a counted link p -> e with e topped: o_T(e) is a summand of the argument of o_T(p)
  lev       : for every level u of r in T with u <= V: v_T(e) is not below u, for every column e of the jump path
  carry     : for every component g of qnS at such u that is not a component of V, at every column e of the jump path:
              g is a component of the argument of o_T(e), or e is topped and g is a component of v_T(e)
usage: nice -n 15 python3 probe_jump_path.py UNTOPPED.pkl [NPROC]  (UNTOPPED.pkl: the third argument of probe_untop_chain.py)"""
import sys, pickle, collections
D = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom'
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD', D]:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, comps, sumN
from vracopy import frames
import ytosk_eval as Y
from multiprocessing import Pool

SROT = [tuple(c) for c in SRO]


def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)


def summ_of(t):
    out = []
    while t:
        out.append((t[0], t[1], Z))
        t = t[2]
    return out


def anc(CT, a, b):
    while b is not None and b > a:
        b = CT.e.par(0, b)
    return b == a


def measure(M):
    M = [tuple(c) for c in M]
    cnt = collections.Counter()
    ex = {}

    def note(k, info):
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]:
            ex[k] = (len(M), ms(M)) + info
    if not M < SROT:
        return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0:
        return cnt, ex
    C = Ctx(M)
    if not C.ok:
        return cnt, ex
    r = C.e.par(2, x)
    q = C.e.par(0, x)
    if r is None or q is None or q == r:
        return cnt, ex
    clM = C.CL(r)
    if clM and clM[-1] == q:
        return cnt, ex
    if C.upg(x - 1) is not None:
        return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok:
        return cnt, ex
    clT = CT.CL(r)
    if not clT:
        return cnt, ex
    c0 = clT[-1]
    if CT.e.topped(c0):
        return cnt, ex
    cnt['untopped c0'] += 1
    # the jump path
    e = q - 1
    path = [e]
    kinds = []
    ok = True
    while e != c0:
        p = CT.e.par(0, e)
        if p is None or not anc(CT, c0, e):
            note('stay: the jump path leaves the subtree of c0', (r, q, c0, path))
            ok = False
            break
        if M[e] == CT.e.bump(p):
            kind = 'bump'
        elif CT.counted(p, e):
            kind = 'counted'
        else:
            kind = 'jump'
        if kind == 'jump':
            f = e - 1
            note('jump: upg_T(e-1) = e %s, e-1 > p %s, e-1 a leaf below p %s, v_T(e-1) = v_T(e) %s' % (
                CT.upg(f) == e, f > p, not CT.ch(f) and anc(CT, p, f), CT.v(f) == CT.v(e)), (r, q, c0, path))
            kinds.append('jump')
            e = f
        else:
            later = [d for d in CT.ch(p) if d > e]
            alljump = all(M[d] != CT.e.bump(p) and not CT.counted(p, d) for d in later)
            if kind == 'counted':
                lastc = CT.CL(p)[-1] == e
                note('sib: counted link, e last child %s, later siblings all jump targets %s, e last counted child %s' % (
                    not later, alljump, lastc), (r, q, c0, path))
                if CT.e.topped(e):
                    note('keep: counted link with e topped: o_T(e) a summand of the argument of o_T(p) %s' % (
                        CT.o(e) in summ_of(CT.o(p)[1])), (r, q, c0, path))
            else:
                note('sib: bump link, e last child %s, later siblings all jump targets %s, p topped %s' % (
                    not later, alljump, CT.e.topped(p)), (r, q, c0, path))
            kinds.append(kind)
            e = p
        path.append(e)
    if not ok:
        return cnt, ex
    note('stay: the jump path ends at c0 (length %d, jumps %d)' % (len(kinds), min(kinds.count('jump'), 3)), (r, q, c0, path))
    V = C.v(r)
    fT, pT = frames(CT)
    UT = {u for u in pT[r] | {CT.v(r)} if not lt(V, u)}
    Sq = Y.add(V, Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])))
    for u in UT:
        for e in path:
            note('lev: v_T(e) not below u %s' % (not lt(CT.v(e), u)), (r, q, c0, path, e))
        cV = comps(u, V)
        for g in comps(u, Sq):
            if g in cV:
                continue
            fail = None
            for i, e in enumerate(path):
                inA = g in comps(u, CT.o(e)[1])
                inV = CT.e.topped(e) and g in comps(u, CT.v(e))
                if not (inA or inV):
                    fail = (e, kinds[i - 1] if i else 'start')
                    break
            note('carry: S(e) along the jump path %s%s' % (fail is None, '' if fail is None else ' (first failure after a %s link)' % fail[1]),
                 (r, q, c0, path, kinds, fail))
            note('carry: g in the argument of o_T(c0) %s' % (g in comps(u, CT.o(c0)[1])), (r, q, c0, path))
    return cnt, ex


def work(batch):
    tot = collections.Counter()
    exs = {}
    for M in batch:
        c, e = measure(M)
        tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]:
                exs[k] = v
    return tot, exs


if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter()
    best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 100] for i in range(0, len(data), 100)]):
            tot.update(c)
            for k, v in e.items():
                if k not in best or v[0] < best[k][0]:
                    best[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()):
        print(v, k)
    for k, v in sorted(best.items()):
        print('EX', k, v)
    print('exit=0')
