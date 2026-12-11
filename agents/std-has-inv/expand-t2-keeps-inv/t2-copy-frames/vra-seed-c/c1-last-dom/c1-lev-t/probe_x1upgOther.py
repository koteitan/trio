"""c1-arg-chain (2026-12-11): the columns i of D = DepS M {v(q)} (false part) with row 2 equal to 0 that upgrade to
i + 1 inside D and have P_1(i) = m with m != P_0(i), m != r.  Case (a') of the level field would be such an i that is
the last counted child of a chain member c, with m a chain member.  For each such i: is m on the path of last counted
children from r (LCP), is m below c0, does every step of the row-0 path from m to i go to the last counted child, and
which step fails (the first step m -> e1, or a later step), and whether m has a counted child after i + 1.  Also,
for the child e1 of m on the path: is v(e1) in D (and by which rule), its row 2, is col(e1) = col(i + 1), and the
steps of the path from e1 to i (B: a bump child, C: a counted child, U: another uncounted child).
usage: nice -n 15 python3 probe_x1upgOther.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, SROT
from probe_x1stopDep import deps


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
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
    if not clM: return cnt, ex
    c0 = clM[-1]
    lcp = [r]
    while True:
        cl = C.CL(lcp[-1])
        if not cl: break
        lcp.append(cl[-1])
    Df, Dt, rule = deps(C, M, q)
    for i in sorted(Df):
        if i == q or M[i][2] != 0 or C.upg(i) != i + 1 or (i + 1) not in Df: continue
        m = C.e.par(1, i); p0 = C.e.par(0, i)
        if m == p0 or m == r: continue
        path = [i]
        while path[-1] != m and path[-1] is not None: path.append(C.e.par(0, path[-1]))
        if path[-1] != m: cnt['m not a row-0 ancestor'] += 1; continue
        path.reverse()  # m, e1, ..., i
        fail = None
        for t in range(len(path) - 1):
            cl = C.CL(path[t])
            if not cl or cl[-1] != path[t + 1]:
                fail = 'first' if t == 0 else 'later'
                if t > 0:
                    e = path[t + 1]
                    fail += ' (child counted %s, last child %s)' % (C.counted(path[t], e), C.ch(path[t])[-1] == e)
                break
        a = m
        while a is not None and a != c0: a = C.e.par(0, a)
        below = a == c0 and m != c0
        later_cnt = any(C.counted(m, d) for d in C.ch(m) if d > i + 1)
        e1 = path[1]
        key = 'm on LCP %s; m below c0 %s; path all last counted %s; fail %s; m has a counted child after i+1 %s' % (
            m in lcp, below, fail is None, fail, later_cnt)
        steps = ''
        for t in range(1, len(path) - 1):
            p_, e_ = path[t], path[t + 1]
            steps += 'B' if M[e_] == C.e.bump(p_) else 'C' if C.counted(p_, e_) else 'U'
        key += '; e1 = i %s; e1 in D(false) %s (%s); row2(e1) %d; col(e1) = col(i+1) %s; steps %s' % (
            e1 == i, e1 in Df, rule.get(e1, '-').split('(')[0], M[e1][2], M[e1] == M[i + 1], steps[:6])
        cnt[key] += 1
        if fail is None and len(ex) < 3:
            ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'q', q, 'm', m, 'i', i))
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = []
    with Pool(npr) as pool:
        for cc, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(cc); exs.extend(e)
    for kk, v in sorted(tot.items()): print(v, kk)
    for e in sorted(exs, key=lambda e: e[0])[:3]: print('EX', e)
