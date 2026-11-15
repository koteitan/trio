"""lb-t2-bump probe 4 (2026-11-15): the frame of (o, p) in the sub-class B1 (q counted at p = P_0(q)), n = 2..NMAX.
Old: o_A(p) = psi_{v_p}(spArg(v_p, pre, o_A(q))), o_A(q) = psi_{vA(q)}(0).
New: o_N(p) = psi_{v_p}(spArg(v_p, pre, o_N(q))), o_N(q) = psi_{vN(q)}(Y').
Measured: the frame equalities, the trigger at p on the new side, and candidate conditions on Y'.
usage: CAP=6000 NMAX=5 nice -n 15 python3 p4_b1.py std_a.pkl ..."""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, sumN
import probe as PL
import trio
import ytosk_eval as Y
from pv2 import load
NMAX = int(os.environ.get('NMAX', '5'))
le = PL.le
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def head(t): return (t[0], t[1], Z) if t else Z
def Om(v): return (v, Z, Z)
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None or M[x] != CA.e.bump(q): return cnt, ex
    p = CA.e.par(0, q)
    if p is None or M[q] == CA.e.bump(p) or not CA.counted(p, q): return cnt, ex
    cnt['B1'] += 1
    vp = CA.v(p); vq = CA.v(q)
    L = [d for d in CA.ch(p) if d != q]
    pre = CA.pre(p, L)
    note('A: o(q) = psi_{v(q)}(0)', CA.o(q) == (vq, Z, Z))
    note('A: o(p) = psi_{v_p}(pre + o(q))', CA.o(p) == (vp, Y.add(pre, CA.o(q)), Z))
    note('A: q last child of p', CA.ch(p)[-1] == q)
    r = CA.e.par(2, x); m1 = CA.e.par(1, q)
    cnt['p == r: %s, P1(q) == r: %s, P1(q) == p: %s' % (p == r, m1 == r, m1 == p)] += 1
    for n in range(2, NMAX + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N not ok'] += 1; continue
        k = n - 2; eta = natT(k)
        note('N: v(p) same', CN.v(p) == vp)
        note('N: children of p same, q counted', CN.ch(p) == CA.ch(p) and CN.counted(p, q))
        note('N: pre same', CN.pre(p, L) == pre)
        oq = CN.o(q); s1, Y1, _ = oq
        note('N: o(p) = psi_{v_p}(spArg(v_p, pre, o_N(q)))', CN.o(p) == Y.sp(vp, pre, oq))
        note('N: CL(q) = [x]', CN.CL(q) == [x])
        trig = lt(pre, Y1) and lt(Om(vp), oq)
        note('N: trigger at p', trig, (n,))
        Uk = PL.fsD(vq, eta); Un = PL.fsD(vq, natT(n))
        newarg = CN.o(p)[1]
        note('n=%d LB strict: pre + Om(U_k) < new arg' % n, lt(Y.add(pre, Om(Uk)), newarg), (n,))
        note('UB: new arg <= old arg', le(newarg, CA.o(p)[1]), (n,))
        h = head(Y1)
        note('Y1 single', Y1[2] == Z, (n, Y.tstr(Y1)))
        note('pre < head(Y1)', lt(pre, h), (n, Y.tstr(pre), Y.tstr(Y1)))
        note('head(Y1) has zero argument', h[1] == Z, (n, Y.tstr(Y1)))
        note('Om(U_n) <= head(Y1)', le(Om(Un), h), (n, Y.tstr(Y1), Y.tstr(Un)))
        note('Om(U_{n-1}) <= head(Y1)', le(Om(PL.fsD(vq, natT(n - 1))), h), (n, Y.tstr(Y1)))
        note('n=%d Om(U_k) < head(Y1)' % n, lt(Om(Uk), h), (n, Y.tstr(Y1)))
        note('Om(vN(q) + 1) <= head(Y1)', le(Om(Y.add(s1, (Z, Z, Z))), h), (n, Y.tstr(Y1)))
        note('head(Y1) = Om(U_n)', h == Om(Un), (n, Y.tstr(Y1), Y.tstr(Un)))
        note('vN(q) = U_1', s1 == PL.fsD(vq, natT(1)), (n, Y.tstr(s1), Y.tstr(vq)))
        note('vN(q) = fsD-like: U_1 <= vN(q) < vA(q)', le(PL.fsD(vq, natT(1)), s1) and lt(s1, vq), (n,))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
