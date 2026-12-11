"""c1-lev-t (2026-12-11): the chain ArgChZ.  Start at c = r.  At c with CL_M(c) = pre ++ [b], B = spArg(v_M(c), 0,
Σ o_M(pre)):
- if the step of b does not rewrite in M (nn): v_T(b) ⊴ v_M(b) when arg_T(b) = 0, and v(c) < v_T(b) ⟺ v(c) < v_M(b)
  (o(b) is at least Ω_{v(c)+1} in T exactly when in M); the chain ends;
- if it rewrites in M (tt): B < arg_T(b) when arg_T(b), arg_M(b) are both high (all summands ≥ Ω_{v(b)+1}); the chain
  goes on at b.
Every failure is printed; also counted: the depth and whether the step also rewrites in T at every tt frame.
usage: nice -n 15 python3 probe_x1z.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
import probe_x1chain as PC
from probe_x1chain import Ctx, Z, lt, spa, sumN, LE, SROT, high


def lhdE(a, b): return a == b or LE.lhd(a, b)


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
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    cnt['C1 matrices'] += 1
    c = r; depth = 0; fails = []
    while True:
        cl = C.CL(c)
        if not cl: end = 'nil'; break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b); oT = CT.o(b); s = oM[0]
        tM = lt(B, oM[1]) and lt((V, Z, Z), oM)
        tT = lt(spa(CT.v(c), sumN([CT.o(d) for d in pre])), oT[1]) and lt((CT.v(c), Z, Z), oT)
        if not tM:
            end = 'nn'
            if tT: fails.append('nn: rewrites in T')
            if oT[1] == Z and not lhdE(CT.v(b), C.v(b)): fails.append('nn0')
            if lt(V, CT.v(b)) != lt(V, C.v(b)): fails.append('nn: level (v(c) < v_T(b) %s, < v_M(b) %s)' % (
                lt(V, CT.v(b)), lt(V, C.v(b))))
            cnt['nn: v(c) < v(b) %s' % lt(V, C.v(b))] += 1
            break
        if not tT: fails.append('tt: no rewrite in T')
        hh = high(oT[1], s) and high(oM[1], s)
        cnt['tt frame, both high %s' % hh] += 1
        if hh and not lt(B, oT[1]): fails.append('tt: high and B not below arg_T(b)')
        depth += 1; c = b
    cnt['depth %d, end %s' % (depth, end)] += 1
    for f in fails:
        cnt['FAIL ' + f] += 1
    if fails: ex.append((len(M), str(M), fails, c, depth))
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = []
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(c); exs.extend(e)
    for k, v in sorted(tot.items()): print(v, k)
    exs.sort(key=lambda e: (e[0], e[1]))
    for e in exs[:12]: print('EX', e)
