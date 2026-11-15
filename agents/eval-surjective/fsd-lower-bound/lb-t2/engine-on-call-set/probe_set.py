"""Helpers shared by probe_walk.py (and the first, all-of-D form of the measurement, kept below).

Hypotheses of the engine on a call set (lb_engine_set), t = 2 (2026-11-15).

A below SRO, x = last column with row 2 = 1, N = A[n] (n = 2, 3), eta = natT(n - 2), X = x.
rho = valuation of A, sigma = valuation of N.
D  = the calls (b, i), i < x, whose value differs between A and N   (so hOffO / hOffV hold by definition).
A call of D is NON-BASE iff
   (eq)    sigma satisfies the equation of A at the call (oRhs A sigma i = sigma.o i, vRhs A sigma i = sigma.v i), and
   (shape) OShapeS A D i / VShapeS A D i holds (exactly one dependency in D, of the four frame types).
The other calls of D are the BASES.
Measured:
   - the set of bases is inside the expected set of the class
       cnt : {(o, q)}      bump : {(v, q), (o, q)}      upg : {(v, x-1), (o, q)}       (q = P_0(x))
   - RO at the o bases and RS at the v bases, field by field (the exact Lean form of V3LBEngine.RO / RS)
   - hLeaf at an o frame whose D child is an o base: which of the three alternatives hold
   - hSo, hSv (single / standard form of the new values on D)
   - the conclusion: RO / RS at every call of D (must follow from the engine; a sanity check of the statement)
   - which frame types occur at the non-base calls, and whether the upgrade target is i + 1
"""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tmp/claude', R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, isOT
import probe as PL
import trio
import ytosk_eval as Y
from pv2 import load
ONE = (Z, Z, Z)
le = PL.le
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def summ(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out
def last(t):
    while t and t[2]: t = t[2]
    return t if not t else (t[0], t[1], Z)
def isSucc(t): return t != Z and last(t) == ONE
def single(t): return t != Z and t[2] == Z and isOT(t)

def oRhsM(CA, so, sv, i):
    S = Z
    for c in CA.ch(i):
        if CA.counted(i, c): S = Y.sf(Y.add(S, so(c)))
    return Y.sf((sv(i), S, Z))
def vRhsM(CA, M, so, sv, i):
    if M[i][1] == 0: return Z
    p = CA.e.par(1, i); vp = sv(p) if p is not None else Z
    if M[i][2] == 0:
        u = CA.upg(i)
        return Y.sf(Y.add(vp, last(sv(u)) if u is not None else ONE))
    pp = ONE
    for j in CA.ch(i):
        if M[j] == CA.e.bump(i):
            qq = Z
            for k in CA.ch(j): qq = Y.sf(Y.add(qq, so(k)))
            pp = Y.sf(Y.add(pp, Y.omega(qq)))
    return Y.sf(Y.add(vp, Y.omega(pp)))

def oshape(CA, D, i):
    """OShapeS. Returns (kind, c) or None."""
    cl = CA.CL(i)
    if ('v', i) in D:
        return ('osub', None) if not cl else None
    if not cl: return None
    c = cl[-1]
    if ('o', c) not in D: return None
    if any(('o', d) in D for d in cl[:-1]): return None
    return ('ochild', c)
def vshape(CA, M, D, i):
    """VShapeS. Returns (kind, k) or None."""
    if M[i][1] == 0: return None
    p = CA.e.par(1, i)
    if p is not None and ('v', p) in D: return None
    if M[i][2] == 0:
        u = CA.upg(i)
        if u is None or ('v', u) not in D: return None
        return ('vupg' if u == i + 1 else 'vupg-anc', u)
    ch = CA.ch(i)
    if not ch: return None
    j = ch[-1]
    if M[j] != CA.e.bump(i): return None
    chj = CA.ch(j)
    if not chj: return None
    k = chj[-1]
    if ('o', k) not in D: return None
    if any(('o', d) in D for d in chj[:-1]): return None
    for d in ch[:-1]:
        if M[d] == CA.e.bump(i) and any(('o', e) in D for e in CA.ch(d)): return None
    return ('vbump', k)

def ro_fields(eta, a, a2):
    """The fields of RO eta a a2; returns the list of failing field names."""
    bad = []
    if not (a != Z and a[2] == Z and isOT(a)): bad.append('a single'); return bad
    if not (a2 != Z and a2[2] == Z and isOT(a2)): bad.append("a' single"); return bad
    if isSucc(a[1]): bad.append('y not succ')
    if a == ONE: bad.append('a != 1')
    f = PL.fsD(a, eta)
    if not le(f, a2): bad.append('LB')
    if not le(a2, a): bad.append('UB')
    if not (eta != Z or lt(f, a2)): bad.append('strict or eta != 0')
    return bad
def rs_fields(eta, v, v2):
    """RS eta v v2: v = B ++ W, v2 = B ++ Q ++ W', every summand of Q in [W', W), RO eta W W'."""
    sv_, sv2 = summ(v), summ(v2)
    if not sv_ or not sv2: return ['nonzero']
    B, W = sv_[:-1], sv_[-1]
    W2 = sv2[-1]
    if sv2[:len(B)] != B or len(sv2) < len(B) + 1: return ['prefix B']
    Q = sv2[len(B):-1]
    bad = []
    if not all(le(W2, q) and lt(q, W) for q in Q): bad.append('Q in [W2, W)')
    bad += ['W: ' + f for f in ro_fields(eta, W, W2)]
    return bad

def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    def seen(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None: return cnt, ex
    xb = M[x] == CA.e.bump(q)
    xu = CA.upg(x - 1) == x
    cls = 'bump' if xb else ('upg' if xu else 'cnt')
    if xb and xu: cnt['class x: bump and upg'] += 1
    cnt['class x: %s' % cls] += 1
    expect = {'cnt': {('o', q)}, 'bump': {('v', q), ('o', q)}, 'upg': {('v', x - 1), ('o', q)}}[cls]
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N not ok'] += 1; continue
        cnt['%s instances (A, n)' % cls] += 1
        eta = natT(n - 2)
        ro, rv, so, sv = CA.o, CA.v, CN.o, CN.v
        D = set()
        for i in range(x):
            if ro(i) != so(i): D.add(('o', i))
            if rv(i) != sv(i): D.add(('v', i))
        note('%s D nonempty' % cls, bool(D), (n,))
        bases = set(); shp = {}
        for (k, i) in D:
            if k == 'o':
                eq = oRhsM(CA, so, sv, i) == so(i); sh = oshape(CA, D, i)
            else:
                eq = vRhsM(CA, M, so, sv, i) == sv(i); sh = vshape(CA, M, D, i)
            if eq and sh is not None:
                shp[(k, i)] = sh; cnt['%s nonbase frame %s' % (cls, sh[0])] += 1
            else:
                bases.add((k, i))
                rel = 'q' if i == q else ('x-1' if i == x - 1 else 'other')
                seen('%s base (%s,%s) eq=%s shape=%s' % (cls, k, rel, eq, sh is not None), (n, (k, i)))
        note('%s bases inside expected' % cls, bases <= expect, (n, sorted(bases), q))
        seen('%s base set %s' % (cls, sorted(('%s,%s' % (k, 'q' if i == q else ('x-1' if i == x - 1 else 'other')))
                                              for (k, i) in bases)), (n,))
        # RO / RS at the bases
        for (k, i) in bases:
            rel = 'q' if i == q else ('x-1' if i == x - 1 else 'other')
            if k == 'o':
                bad = ro_fields(eta, ro(i), so(i))
                note('%s base (o,%s) RO' % (cls, rel), not bad, (n, i, bad))
                zz = (ro(i)[1] != Z) or (so(i)[1] == Z)
                note('%s base (o,%s) zero stays zero' % (cls, rel), zz, (n, i))
            else:
                bad = rs_fields(eta, rv(i), sv(i))
                note('%s base (v,%s) RS' % (cls, rel), not bad, (n, i, bad))
        # hSo, hSv
        for (k, i) in D:
            if k == 'o': note('%s hSo' % cls, single(so(i)), (n, i))
            else: note('%s hSv' % cls, isOT(sv(i)), (n, i))
        # hLeaf: a non-base o call, v not in D, whose D child is an o base
        for (k, i), sh in shp.items():
            if k != 'o' or sh[0] != 'ochild': continue
            c = sh[1]
            if ('o', c) not in bases: continue
            cl = CA.CL(i); L = [d for d in CA.ch(i) if d < c]
            a1 = le(so(i), ro(i))
            pre = CA.pre(i, L); s2, y2, _ = so(c)
            trig = lt(pre, y2) and lt((rv(i), Z, Z), (s2, y2, Z))
            a2 = not trig
            a3 = (ro(c)[1] != Z) or (so(c)[1] == Z)
            note('%s hLeaf (some alternative)' % cls, a1 or a2 or a3, (n, i, c))
            cnt['%s hLeaf alternatives ub=%s notrig=%s zero=%s' % (cls, a1, a2, a3)] += 1
        # conclusion
        for (k, i) in D:
            if k == 'o':
                bad = ro_fields(eta, ro(i), so(i))
                note('%s conclusion RO on D' % cls, not bad, (n, i, bad))
            else:
                bad = rs_fields(eta, rv(i), sv(i))
                note('%s conclusion RS on D' % cls, not bad, (n, i, bad))
        # the last root is in D
        Rt = x
        while M[Rt] != (0, 0, 0): Rt = CA.e.par(0, Rt)
        note('%s (o, Rt) in D' % cls, ('o', Rt) in D, (n, Rt))
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    NP = int(os.environ.get('NP', '2'))
    sets = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(NP) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print('# done', f.split('/')[-1], len(data), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
