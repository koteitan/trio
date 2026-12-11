"""c1-arg-chain (2026-12-11): how much of the field B < arg_T(c0) is a fact about terms.  On matrices where the premise
holds (probe_x1ttB2.measure), with B = Omega_{v(d)} and the first summands psi_sT(yT) of arg_T(c0) and psi_sM(yM) of
arg_M(c0): (a) sT = sM > v(d) (then B < Omega_{sT} <= arg_T(c0) with no fact about the matrix); (b) sT = sM = v(d);
(c) sT != sM, with v(d) against sT; and, in (c), whether the subscripts sT, sM in turn have first summands with the same
subscript (the change is one level deeper).
usage: nice -n 15 python3 probe_ttBcls.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, T
from probe_x1ttB2 import measure as premise, mstr


def cmp(a, b): return 'eq' if a == b else ('lt' if lt(a, b) else 'gt')


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    c0, _ = premise(M)
    if not c0: return cnt, ex
    x = len(M) - 1; C = Ctx(M); CT = Ctx(M[:x])
    r = C.e.par(2, x); cl = C.CL(r); d = cl[-2]; b = cl[-1]
    vd = C.v(d); yT = CT.o(b)[1]; yM = C.o(b)[1]
    sT, sM = yT[0], yM[0]
    if sT == sM:
        key = '(a) sT = sM, v(d) %s sT' % cmp(vd, sT) if vd != sT else '(b) sT = sM = v(d); yT %s yM, yT = 0 %s' % (cmp(yT[1], yM[1]), yT[1] == Z)
    else:
        deeper = bool(sT) and bool(sM) and sT[0] == sM[0]
        key = '(c) sT != sM (sT %s sM), v(d) %s sT; first summands of sT, sM with the same subscript %s' % (cmp(sT, sM), cmp(vd, sT), deeper)
    cnt[key] += 1
    if len(ex) < 1: ex.append((len(M), mstr(M), key, 'v(d)', T(vd), 'sT', T(sT), 'sM', T(sM)))
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = {}
    with Pool(npr) as pool:
        for cc, e in pool.imap_unordered(measure, data, chunksize=50):
            tot.update(cc)
            for x in e:
                if x[2] not in exs or x[0] < exs[x[2]][0]: exs[x[2]] = x
    for kk, v in sorted(tot.items()): print(v, kk)
    for k in sorted(exs): print('EX', exs[k])
