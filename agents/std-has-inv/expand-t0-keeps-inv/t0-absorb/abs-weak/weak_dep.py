"""abs-weak: at the columns where the drop-side absorption fails, does the bump term change in M[n]?
(2026-11-16, agent T0)
M below SRO, x = last column (a,0,0), r = P_0(x), T = M.take x, N = M[n], n = 2, 3.
For every bump-type column i < r where the drop-side absorption fails (some summand q of v(P_1 i) with
W_T <= q < W_M and not q <| W_M):
  W_N = W_M  (then the window of AbsAt is empty; proved in Lean for the columns whose v does not depend on x)
  AbsAt, BadAbsShape, UpgAbsShape
  BadShape1 M i (the part of BadAbsShape that speaks of M alone)
  T0AbsWeakRes4: BadShape1 M i, or for n = 2, 3: AbsAt or UpgAbsShape
The matrix M[n] is evaluated only at the steps that have such a column.
usage: CAP=10000 nice -n 15 python3 weak_dep.py OUT.log set1.pkl ...      (one process)"""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds')
from common import *
from pv2 import load
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-absorb')
from absorb import bad_abs_shape, upg_abs_shape
def shape1(C, i):
    m = C.e.par(0, i)
    if m is None or C.e.par(1, i) != m or C.CL(i): return False
    clm = C.CL(m)
    if not clm or clm[-1] != i: return False
    return all(C.upg(j) != i for j in range(len(C.M)))
def measure(m, cnt, ex):
    M = list(map(tuple, m))
    if not M < SRO: return
    x = len(M) - 1
    if x < 2 or M[x][1] != 0 or M[x][2] != 0 or M[x] == (0, 0, 0): return
    C = Ctx(M)
    if not C.ok: return
    r = C.e.par(0, x)
    if r is None: return
    cols = [i for i in range(r) if C.e12(i)]
    cnt['t0 steps'] += 1
    if not cols: return
    T = Ctx(M[:x])
    if not T.ok: return
    bad = []
    for i in cols:
        WM, WT = C.bumpW(i), T.bumpW(i)
        tw = [q for q in summ(C.vOpt1(i)) if not lt(q, WT) and lt(q, WM)]
        if tw and not all(lhd(q, WM) for q in tw): bad.append(i)
    if not bad: return
    cnt['steps with a failing column'] += 1
    s1 = {i: shape1(C, i) for i in bad}
    alt = {i: True for i in bad}
    for i in bad: cnt['failing column: BadShape1 M i = %s' % s1[i]] += 1
    for n in (2, 3):
        CN = Ctx(expand(M, n))
        if not CN.ok: cnt['N eval fails'] += 1; continue
        for i in bad:
            WM, WN = C.bumpW(i), CN.bumpW(i)
            nw = [q for q in summ(C.vOpt1(i)) if not lt(q, W2) and not lt(q, WN) and lt(q, WM)]
            absat = all(lhd(q, WM) for q in nw)
            bs = bad_abs_shape(C, CN, i); us = upg_abs_shape(C, CN, i)
            key = 'W_N %s W_M, v_N %s v_M: AbsAt=%s BadAbsShape=%s UpgAbsShape=%s' % (
                '=' if WN == WM else '!=', '=' if CN.v(i) == C.v(i) else '!=', absat, bs, us)
            cnt[key] += 1
            if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), 'n=%d i=%d r=%d' % (n, i, r))
            if WN != WM:
                ok = absat or bs or us
                cnt['T0AbsWeakRes3 (W_N != W_M)=%s' % ok] += 1
            if not (absat or us): alt[i] = False
            if s1[i] != bs: cnt['BadShape1 M i and BadAbsShape M N i differ'] += 1
    for i in bad:
        ok4 = s1[i] or alt[i]
        key = 'T0AbsWeakRes4=%s (BadShape1 %s, AbsAt or UpgAbsShape for n = 2, 3: %s)' % (ok4, s1[i], alt[i])
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), 'i=%d r=%d' % (i, r))
if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '0'))
    outf = sys.argv[1]
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[2:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}; nm_tot = 0
    with open(outf, 'w') as fo:
        for f in sets:
            nm = f.split('/')[-1]
            if os.path.getsize(f) == 0: continue
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for m in data:
                try: measure(m, tot, exs)
                except Exception as e: tot['error'] += 1
            nm_tot += len(data)
            fo.write('%s %d %s\n' % (nm, len(data), json.dumps(dict(tot)))); fo.flush()
        fo.write('TOTAL matrices %d\n' % nm_tot)
        for k, v in sorted(tot.items()): fo.write('  %s: %d\n' % (k, v))
        for k, v in sorted(exs.items()): fo.write('example [%s]: %s  %s\n' % (k, v[1], v[2]))
