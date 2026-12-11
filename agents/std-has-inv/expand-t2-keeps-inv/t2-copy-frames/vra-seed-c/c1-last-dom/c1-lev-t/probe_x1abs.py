"""c1-lev-t (2026-12-11): the absorption AbsWN of the drop T = M.take x in case C1 (the hypothesis hAbs of
deps_lhd_gen, V3DepLhd).  At every column i < x with rows 1 and 2 nonzero, for every summand s of v_M(P_1 i):
the premise is "not s < ψ_0(2), not s < bumpW_T(i), s < bumpW_M(i)"; the conclusion is s ◁ bumpW_M(i).
Counted: columns with a changed bumpW, premise instances, failures; whether i = q.
usage: nice -n 15 python3 probe_x1abs.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, SROT, LE
from probe_inv3_prefix import summ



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
    psi02 = (Z, (Z, Z, (Z, Z, Z)), Z)
    for i in range(x):
        if M[i][1] == 0 or M[i][2] == 0: continue
        wT, wM = CT.bumpW(i), C.bumpW(i)
        if wT == wM: continue
        cnt['changed bumpW (i = q %s)' % (i == q)] += 1
        m = C.e.par(1, i)
        V = C.v(m) if m is not None else Z
        if i != q:
            ss = summ(V)
            cnt['i != q: summands of v(P_1 i): all < bumpW_T %s, some >= bumpW_M %s, V = 0 %s, P_1(i) = P_0(i) %s' % (
                all(lt(s, wT) for s in ss), any(not lt(s, wM) for s in ss), V == Z, m == C.e.par(0, i))] += 1
        for s in summ(V):
            if lt(s, psi02) or lt(s, wT) or not lt(s, wM): continue
            ok = LE.lhd(s, wM)
            cnt['premise (i = q %s): s lhd bumpW_M %s' % (i == q, ok)] += 1
            if not ok and len(ex) < 3: ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), i))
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
    for e in sorted(exs)[:3]: print('EX', e)
