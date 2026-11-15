"""Case C2: the residuals of V3AC2Root.lean in their Lean form, and the targets, for n = 2 .. nmax.
  C2LastShape  : LhdE (o_N c0) (o_M c0);  v_N c0 != v_M c0  ->  o_M c0 = psi (v_M c0) 0  and  Lhd z (v_N c0) (v_M c0)
  C2LastRw     : the frame of c0 rewrites in M  ->  LhdE (step V B s' y') (step V B s y)
  C2LastRwHi   : the same, only when the high parts of y' and y at Omega_{s+1} differ
  C2QFrame     : QPHs, QVSF, QFC at the frame of q (state = state after CL_M(r) with the values of N)
  C2QFrameW    : QPHs, QFC, and QVSF only when the frame of q does not rewrite with a nonzero high part
  T2C2RootRel4 : LhdE (spArg V 0 (sum o_N over CL_M r)) (spArg V 0 (sum o_M over CL_M r))
  T2C2Kids     : CL_N r = CL_M r ++ [q], v_N r = v_M r, o_N = o_M on Lc0, field 2 at c0
Input: json lists of matrices (non-C2 matrices are skipped).  Lhd is decided exactly (tools/lhd_exact.py).
Usage: nice -n 15 python3 probe_c2res.py nmax file.json [file.json ...]"""
import sys, os, json, collections
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/codex', R + '/tmp/wf/WfInvX', R + '/tmp/claude']:
    sys.path.insert(0, p)
import audit as A
import trio
import ytosk_eval as Y
from probe_inv3_prefix import Z, ONE, lt, le, isOT, spa, sumN, summ, split, succ, last, app
from lhd_exact import comps, lhd, lhdE
from probe_fdsh import H
from fdom_exact import frame_dom
SRO = [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0)]
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def step(a, b, s, y):
    if lt(b, y) and lt((a, Z, Z), (s, y, Z)): return H(s, y)
    return Y.add(b, (s, y, Z))
def c2(M):
    """(C, r, q, Lc0, c0) if M is a C2 matrix below SRO with CL_M(r) nonempty, else None."""
    if not M < SRO: return None
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return None
    C = A.ctx(M)
    if not C.ok: return None
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return None
    clM = C.CL(r)
    if (clM and clM[-1] == q) or C.upg(x - 1) is None or not clM: return None
    return C, r, q, clM[:-1], clM[-1]
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s.%s' % (key, ok)] += 1
        if ok is False and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    fr = c2(M)
    if fr is None: cnt['not C2'] += 1; return cnt, ex
    C, r, q, Lc0, c0 = fr
    cnt['C2 matrices'] += 1
    cnt['shape: len(Lc0) = %d' % min(len(Lc0), 3)] += 1
    clM = Lc0 + [c0]; V = C.v(r)
    B = spa(V, sumN([C.o(d) for d in Lc0]))
    s, y, _ = C.o(c0)
    tM = lt(B, y) and lt((V, Z, Z), (s, y, Z))
    XM = spa(V, sumN([C.o(d) for d in clM]))
    cnt['shape: frame of c0 rewrites in M: %s, B = 0: %s' % (tM, B == Z)] += 1
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: cnt['unresolved N'] += 1; continue
        cnt['pairs (M, n)'] += 1
        note('T2C2Kids: CL_N(r) = CL_M(r) ++ [q]', CN.CL(r) == clM + [q], n)
        note('T2C2Kids: v_N(r) = v_M(r)', CN.v(r) == V, n)
        note('T2C2Kids: o_N = o_M on Lc0', all(CN.o(d) == C.o(d) for d in Lc0), n)
        s2, y2, _ = CN.o(c0)
        if y2 != Z: note('T2C2Kids: field 2', s2 == s and le(y2, y), n)
        # C2LastShape
        note('C2LastShape: LhdE(o_N c0, o_M c0)', lhdE(CN.o(c0), C.o(c0)), n)
        cnt['c0: o_N = o_M: %s' % (CN.o(c0) == C.o(c0))] += 1
        if CN.v(c0) != C.v(c0):
            note('C2LastShape: v changed -> o_M c0 = psi(v_M c0, 0)', C.o(c0) == (C.v(c0), Z, Z), n)
            note('C2LastShape: v changed -> Lhd(v_N c0, v_M c0)', lhd(CN.v(c0), C.v(c0)), n)
        # C2LastRw
        tN = lt(B, y2) and lt((V, Z, Z), (s2, y2, Z))
        cnt['c0: rewrites in M %s, in N %s' % (tM, tN)] += 1
        if tM: note('C2LastRw', lhdE(step(V, B, s2, y2), step(V, B, s, y)), n)
        if tM:
            hM_, lM_ = split(y, (succ(s), Z, Z)); hN_, lN_ = split(y2, (succ(s), Z, Z))
            if hN_ != hM_:
                note('C2LastRwHi', lhdE(step(V, B, s2, y2), step(V, B, s, y)), n)
                # the frame of the last counted child c of c0 in M (the argument of o(c0) is its state)
                clc = C.CL(c0); c = clc[-1]; a0 = C.v(c0)
                Bc = spa(a0, sumN([C.o(d) for d in clc[:-1]])); sc, yc, _ = C.o(c)
                tc = lt(Bc, yc) and lt((a0, Z, Z), (sc, yc, Z))
                cnt['C2LastRwHi: lo_M = 0: %s, lo_N = 0: %s, rewrites in N: %s, the frame of the last child of c0 rewrites in M: %s, LhdE(y_N, y_M): %s' % (
                    lM_ == Z, lN_ == Z, tN, tc, lhdE(y2, y))] += 1
                # one level down: the last counted child c of c0, in M and in N
                scN, ycN, _ = CN.o(c)
                hc_, lc_ = split(yc, (succ(sc), Z, Z)); hcN_, lcN_ = split(ycN, (succ(sc), Z, Z))
                cnt['C2LastRwHi, one level down: CL_N(c0) = CL_M(c0): %s, same v(c0): %s, same subscript of c: %s, high parts of the arguments of o(c) equal: %s' % (
                    CN.CL(c0) == clc, CN.v(c0) == a0, scN == sc, hcN_ == hc_)] += 1
            cnt['c0 rewrites in M: hi_M = 0: %s, hi_N = hi_M: %s, lo_M = 0: %s, lo_N = 0: %s, s_N = s_M: %s' % (
                hM_ == Z, hN_ == hM_, lM_ == Z, lN_ == Z, s2 == s)] += 1
        # T2C2RootRel4
        XN = spa(V, sumN([CN.o(d) for d in clM]))
        note('T2C2RootRel4', lhdE(XN, XM), n)
        # C2QFrame
        sq, yq, _ = CN.o(q)
        note('C2QFrame: QVSF', all(le(g, (sq, Z, Z)) or le(g, XN) for g in comps(V, sq)), n)
        tq = lt(XN, yq) and lt((V, Z, Z), (sq, yq, Z))
        cnt['q: rewrites %s' % tq] += 1
        hiq = split(yq, (succ(sq), Z, Z))[0]
        cnt['C2QFrameW: instances of the QVSF field (the frame does not rewrite with a nonzero high part): %d' % (0 if (tq and hiq != Z) else 1)] += 1
        if not (tq and hiq != Z):
            note('C2QFrameW: QVSF', all(le(g, (sq, Z, Z)) or le(g, XN) for g in comps(V, sq)), n)
        if tq:
            note('C2QFrame: QFC', frame_dom(V, XN, sq, H(sq, yq)), n)
            hi, lo = split(yq, (succ(sq), Z, Z))
            if XN != Z:
                ok = A.ph3cKindG(XN, hi, lo, sq)
                note('C2QFrame: QPHs', ok, n)
                k = 'eq' if hi == XN else ('pre' if (len(summ(XN)) < len(summ(hi)) and summ(hi)[:len(summ(XN))] == summ(XN)) else 'cut')
                cnt['q: kind %s' % k] += 1
    return cnt, ex
def work(args):
    batch, nmax = args
    tot = collections.Counter(); exs = {}
    for M in batch:
        try: c, e = measure(M, nmax)
        except Exception as err:
            c = collections.Counter({'exception': 1}); e = {'exception': (len(M), mstr(M), repr(err))}
        tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    return tot, exs
if __name__ == '__main__':
    from multiprocessing import Pool
    nmax = int(sys.argv[1]); mats = []; seen = set()
    for f in sys.argv[2:]:
        for m in json.load(open(f)):
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            k = tuple(map(tuple, m))
            if k not in seen: seen.add(k); mats.append(k)
    cap = int(os.environ.get('CAP', '0'))
    if cap: mats = mats[:cap]
    batches = [(mats[i:i + 10], nmax) for i in range(0, len(mats), 10)]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for c, e in pool.imap_unordered(work, batches):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('files', [f.split('/')[-1] for f in sys.argv[2:]], 'distinct matrices', len(mats), 'nmax', nmax)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
