"""Case C2 (t = 2, q = P_0(x) != r, CL_M(r) does not end in q, upg(x-1) = some k): the frames of r in N = M[n].

Examines, frame by frame and field by field, the two targets
  SeedFr QPF M r L r  (QPHs, QF3s)   and   SeedFr QVF M r L r  (QVSF, QFCo = isOT + QFC)
and the facts that a proof would use.  CL_N(r) = Lc0 ++ [c0, q] with CL_M(r) = Lc0 ++ [c0].
Frame kinds: 'early' (child in Lc0), 'c0' (the last counted child of r in M), 'q'.

Input: a json list of matrices (default: the C2 matrices of the 86 sets, c2mats.json next to this file).
Usage: nice -n 15 python3 probe_c2r.py [mats.json] [nmax]
"""
import sys, os, json, collections
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/codex', R + '/tmp/wf/WfInvX', R + '/tmp/claude']:
    sys.path.insert(0, p)
import audit as A
import trio
from probe_inv3_prefix import Z, ONE, lt, le, isOT, spa, sumN, summ, split, succ, last, app
from lhd_exact import comps, lhd, lhdE
from probe_fdsh import H
from fdom_exact import frame_dom
SRO = [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0)]


def tails(t):
    while t:
        yield t; t = t[2]


def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)


def fc3c(a, s, hi):
    if s == a: return s != Z and last(s) != ONE
    lev = hi[0]
    return any(app(s, t) == lev for t in tails(lev) if t != Z)


def frame_fields(a, lv, cv):
    """The four fields at one frame: dict field -> None (antecedent false) / True / False."""
    B = spa(a, sumN(lv)); s, y, _ = cv
    out = {}
    out['QVSF'] = all(le(g, (s, Z, Z)) or le(g, B) for g in comps(a, s))
    trig = lt(B, y) and lt((a, Z, Z), (s, y, Z))
    out['trig'] = trig
    out['QFC'] = frame_dom(a, B, s, H(s, y)) if trig else None
    hi, lo = split(y, (succ(s), Z, Z))
    out['QPHs'] = A.ph3cKindG(B, hi, lo, s) if (trig and B != Z) else None
    out['QF3s'] = fc3c(a, s, hi) if (trig and not lv and hi != Z) else None
    return out


def kind(B, hi, lo, s):
    if hi == B: return 'eq' if lo != Z else 'none'
    sb, sh = summ(B), summ(hi)
    if len(sb) < len(sh) and sh[:len(sb)] == sb: return 'pre'
    return 'cut' if A.ph3cKindG(B, hi, lo, s) else 'none'


def rel(new, old):
    if new == old: return 'eq'
    if lhd(new, old): return 'lhd'
    return 'lt' if lt(new, old) else 'not_lt'


def measure(M, nmax=4):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s.%s' % (key, ok)] += 1
        if ok is False and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: cnt['outside SRO'] += 1; return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    C = A.ctx(M)
    if not C.ok: cnt['unresolved'] += 1; return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if (clM and clM[-1] == q) or C.upg(x - 1) is None: return cnt, ex
    cnt['C2 matrices'] += 1
    V = C.v(r)
    Lc0, c0 = clM[:-1], clM[-1]
    XM = spa(V, sumN([C.o(d) for d in clM]))
    BM = spa(V, sumN([C.o(d) for d in Lc0]))
    prev = None
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: cnt['unresolved N'] += 1; continue
        cnt['frames (M, n)'] += 1
        clN = CN.CL(r); a = CN.v(r)
        note('struct: CL_N(r) = CL_M(r) ++ [q]', clN == clM + [q], n)
        note('struct: v_N(r) = v_M(r)', a == V, n)
        if clN != clM + [q] or a != V: continue
        # ---- the children of r ----
        note('kids: o_N(d) = o_M(d) on Lc0', all(CN.o(d) == C.o(d) for d in Lc0), n)
        oN, oM = CN.o(c0), C.o(c0)
        cnt['c0: o_N vs o_M: %s' % rel(oN, oM)] += 1
        cnt['c0: v_N vs v_M: %s' % rel(CN.v(c0), C.v(c0))] += 1
        cnt['c0: arg M %s, arg N %s, CL_M(c0) %s' % ('0' if oM[1] == Z else 'pos', '0' if oN[1] == Z else 'pos',
                                                    'empty' if not C.CL(c0) else 'nonempty')] += 1
        tM = lt(BM, oM[1]) and lt((V, Z, Z), (oM[0], oM[1], Z))
        BN = spa(V, sumN([CN.o(d) for d in Lc0]))
        tN = lt(BN, oN[1]) and lt((V, Z, Z), (oN[0], oN[1], Z))
        cnt['c0: trigger M %s, N %s' % (tM, tN)] += 1
        # n-independence of the children before q
        cur = tuple(CN.o(d) for d in clM)
        if prev is not None: note('kids: o_N(d), d in CL_M(r), independent of n', cur == prev, n)
        prev = cur
        # ---- T2C2RootRel4 ----
        XN = spa(V, sumN([CN.o(d) for d in clM]))
        cnt['rootrel: X_N vs X_M: %s' % rel(XN, XM)] += 1
        note('T2C2RootRel4', lhdE(XN, XM), n)
        # ---- the frames ----
        for j, c in enumerate(clN):
            fk = 'early' if j < len(Lc0) else ('c0' if c == c0 else 'q')
            lv = [CN.o(d) for d in clN[:j]]
            f = frame_fields(a, lv, CN.o(c))
            cnt['%s: trigger %s' % (fk, f['trig'])] += 1
            note('%s: isOT child' % fk, isOT(CN.o(c)), (n, c))
            for fld in ('QVSF', 'QFC', 'QPHs', 'QF3s'):
                if f[fld] is not None: note('%s: %s' % (fk, fld), f[fld], (n, c))
            if fk == 'q':
                B = spa(a, sumN(lv)); s, y, _ = CN.o(c)
                cnt['q: state before is 0: %s' % (B == Z)] += 1
                hi, lo = split(y, (succ(s), Z, Z))
                if f['trig'] and B != Z: cnt['q: kind %s, lo %s' % (kind(B, hi, lo, s), '0' if lo == Z else 'pos')] += 1
                cnt['q: B vs y: %s' % ('B < y' if lt(B, y) else ('B = y' if B == y else 'B > y'))] += 1
            if fk == 'c0':
                # the same frame in M
                fM = frame_fields(V, [C.o(d) for d in Lc0], C.o(c0))
                for fld in ('QFC', 'QPHs', 'QF3s'):
                    cnt['c0: %s antecedent M %s, N %s' % (fld, fM[fld] is not None, f[fld] is not None)] += 1
    return cnt, ex


def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        try:
            c, e = measure(M, NMAX)
        except Exception as err:
            c = collections.Counter({'exception': 1}); e = {'exception': (len(M), mstr(M), repr(err))}
        tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    return tot, exs


NMAX = 4
if __name__ == '__main__':
    from multiprocessing import Pool
    here = os.path.dirname(os.path.abspath(__file__))
    f = sys.argv[1] if len(sys.argv) > 1 else here + '/c2mats.json'
    NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    mats = json.load(open(f))
    cap = int(os.environ.get('CAP', '0'))
    if cap: mats = mats[:cap]
    batches = [mats[i:i + 20] for i in range(0, len(mats), 20)]
    tot = collections.Counter(); exs = {}
    with Pool(2, initializer=lambda: globals().__setitem__('NMAX', NMAX)) as pool:
        for c, e in pool.imap_unordered(work, batches):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
