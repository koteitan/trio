"""The remaining residual StepMonoSib1 (2026-11-15): the pairs (p, u, w) of N = M[n] (n = 2, 3) with the hypotheses
of SibColU4 and w < x, at the steps of type t = 1.  Classified by the case of the step (q = r or q != r, q = P_0(x),
r = P_1(x)), by v_N(w) = v_M(w) or <, and by the position of w (w < r, w = r, r < w < x)."""
from common import *
import random
def pairs4(C, M):
    for p, u, w in pairs3(C, M):
        if C.upg(w - 1) == w and C.e.topped(u): continue
        yield p, u, w
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def keep(key, info):
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 0 or M[x][1] == 0: return cnt, ex
    CM = Ctx(M)
    if not CM.ok: return cnt, ex
    r = CM.e.par(1, x); q = CM.e.par(0, x)
    if r is None: return cnt, ex
    case = 'qr' if q == r else 'qn'
    cnt['steps %s' % case] += 1
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: continue
        for p, u, w in pairs4(CN, N):
            if w >= x: continue
            rel = 'eq' if CN.v(w) == CM.v(w) else ('lt' if lt(CN.v(w), CM.v(w)) else 'GT!')
            pos = 'w<r' if w < r else ('w=r' if w == r else 'r<w<x')
            key = '%s %s %s' % (case, rel, pos)
            cnt[key] += 1; keep(key, (n, p, u, w))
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
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
