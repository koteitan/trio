"""The two residuals of the route, as stated in Lean (V3ASibStep.lean), 2026-11-15.
M below SRO with a nonzero last column x, N = M[n] for n in NS (default 2, 3).
 StepMonoV3 : for every i < x, v_N(i) <= v_M(i).
 StepMonoSibV3 : the same only at w, for the pairs (p, u, w) of N with the hypotheses of SibColU4 and w < x.
 SibCopyU4  : for every pair (p, u, w) of N with the hypotheses of SibColU4 (adjacent same-column children,
              column not the bump column of p, not both counted, a nonleaf bump child of w, not the inflation
              case) and x <= w:  v_N(w) <= v_N(u).
Also counted: strict / equal in StepMonoV3 per type t, and the kind of the copy pairs
(w a copy root or inside a copy; u before x or not).
usage: CAP=3000 NS=2,3 nice -n 15 python3 resid_route.py [set names]"""
from common import *
import random
NS = [int(a) for a in os.environ.get('NS', '2,3').split(',')]
def pairs4(C, M):
    for p, u, w in pairs3(C, M):
        if C.upg(w - 1) == w and C.e.topped(u): continue
        yield p, u, w
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x] == (0, 0, 0): return cnt, ex
    t = 2 if M[x][2] != 0 else (1 if M[x][1] != 0 else 0)
    CM = Ctx(M)
    if not CM.ok: return cnt, ex
    r = CM.e.par(t, x)
    if r is None: return cnt, ex
    L = x - r
    cnt['steps'] += 1
    for n in NS:
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N not evaluated'] += 1; continue
        bad = [i for i in range(x) if not le(CN.v(i), CM.v(i))]
        note('t%d StepMonoV3' % t, not bad, (n, bad[:3]))
        cnt['t%d columns i<x' % t] += x
        cnt['t%d columns with v_N(i)<v_M(i)' % t] += sum(1 for i in range(x) if CN.v(i) != CM.v(i))
        for p, u, w in pairs4(CN, N):
            if w < x:
                note('t%d StepMonoSibV3' % t, le(CN.v(w), CM.v(w)), (n, p, u, w))
                cnt['t%d StepMonoSibV3 %s' % (t, 'equal' if CN.v(w) == CM.v(w) else 'strict')] += 1
                continue
            root = (w - r) % L == 0
            kind = 't%d copy pair: w %s, u %s' % (t, 'copy root' if root else 'inside a copy', '< x' if u < x else '>= x')
            cnt[kind] += 1
            note('t%d SibCopyU4' % t, le(CN.v(w), CN.v(u)), (n, p, u, w))
            cnt['t%d SibCopyU4 %s' % (t, 'equal' if CN.v(w) == CN.v(u) else 'strict')] += 1
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    names = sys.argv[1:]
    sets = [f for f in SETS if setname(f) in names] if names else small_sets()
    sets.sort(key=os.path.getsize)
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
            print(setname(f), tot['steps'], sum(v for k, v in tot.items() if k.endswith('=False')), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
