"""Route through the expansions for the residual SibColU4 (2026-11-15).
M below SRO with a nonzero last column x, t its type, r = P_t(x), L = x - r, N = M[n] (n = 2, 3), P = M[n-1].
 (G) step monotonicity: for every i < x:  v_N(i) <= v_M(i),  o_N(i) <= o_M(i).
 For the SibColU4 pairs (p, u, w) of N (SibColU3 outside the inflation case):
 (b) w < x:  the pair is a same-column adjacent pair of M;  (loc) v_N(u) = v_M(u);  (mono) v_N(w) <= v_M(w).
 (c) w >= x, w = r + kL a copy root: t = 0, u = w - L;  v_N(w) = v_P(w - L),  v_P(u) <= v_N(u).
 (a) w >= x inside a copy: u >= x too, (u - L, w - L) is a same-column adjacent pair of P,
     and v_N(w) <= v_N(u) iff v_P(w - L) <= v_P(u - L) (order transfer by the copy)."""
from common import *
import random
def pairs4(C, M):
    for p, u, w in pairs3(C, M):
        if C.upg(w - 1) == w and C.e.topped(u): continue
        yield p, u, w
def adj_same(C, M, u, w):
    p = C.e.par(0, u)
    if p is None or C.e.par(0, w) != p or M[u] != M[w]: return False
    ch = C.ch(p)
    return w in ch and u in ch and ch.index(w) == ch.index(u) + 1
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
    Cs = {1: Ctx(M[:x])}
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        Cs[n] = Ctx(N)
        if not Cs[n].ok or not Cs[n - 1].ok: break
        CN, CP = Cs[n], Cs[n - 1]; P = CP.M
        okv = all(le(CN.v(i), CM.v(i)) for i in range(x)); oko = all(le(CN.o(i), CM.o(i)) for i in range(x))
        note('t%d G v_N(i)<=v_M(i) all i<x' % t, okv, (n,))
        note('t%d G o_N(i)<=o_M(i) all i<x' % t, oko, (n,))
        for p, u, w in pairs4(CN, N):
            if w < x:
                cnt['t%d b' % t] += 1
                note('t%d b pair of M' % t, adj_same(CM, M, u, w), (n, p, u, w))
                note('t%d b loc v_N(u)=v_M(u)' % t, CN.v(u) == CM.v(u), (n, p, u, w))
                note('t%d b mono v_N(w)<=v_M(w)' % t, le(CN.v(w), CM.v(w)), (n, p, u, w))
                cnt['t%d b v_N(w)%sv_M(w)' % (t, '=' if CN.v(w) == CM.v(w) else '<')] += 1
            elif (w - r) % L == 0:
                cnt['t%d c' % t] += 1
                note('t%d c u=w-L' % t, u == w - L, (n, p, u, w))
                note('t%d c v_N(w)=v_P(w-L)' % t, CN.v(w) == CP.v(w - L), (n, p, u, w))
                note('t%d c v_P(u)<=v_N(u)' % t, u < len(P) and le(CP.v(u), CN.v(u)), (n, p, u, w))
            else:
                cnt['t%d a' % t] += 1
                note('t%d a u>=x' % t, u >= x, (n, p, u, w))
                if u >= x:
                    note('t%d a pair of P' % t, adj_same(CP, P, u - L, w - L), (n, p, u, w))
                    note('t%d a v_P(w-L)<=v_P(u-L)' % t, le(CP.v(w - L), CP.v(u - L)), (n, p, u, w))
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
            print(setname(f), sum(v for k, v in tot.items() if k.endswith('=False')), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
