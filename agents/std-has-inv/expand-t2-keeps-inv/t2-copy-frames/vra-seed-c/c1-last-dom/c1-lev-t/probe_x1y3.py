"""c1-lev-t (2026-12-11): the residual C1ArgChY3 (V3C1ArgY3.lean) as stated.  Start at c = r with CL_M(c):
nil: CL_M(c) = [];  otherwise b = last of CL_M(c), pre the rest, B = spArg(v_M(c), 0, sum of o_M over pre);
if the step of b does not rewrite in M: nn, which needs v_T(b) ⊴ v_M(b) when arg_T(b) = 0;
if it rewrites in M: with s = v_M(b), if arg_T(b) and arg_M(b) are both high (no summand below Ω_{s+1}) it is hi,
which needs B < arg_T(b), and the chain goes on at b; otherwise lo, which needs the high parts equal and both low parts
nonzero (then B ≤ the high part, checked).  (C1ArgChY2 asked pre = [] at a rewriting frame: false, descA_unt.)
Every failure is printed.
usage: nice -n 15 python3 probe_x1y2.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
import probe_x1chain as PC
from probe_x1chain import Ctx, Z, lt, spa, sumN, LE, SROT, high, low, hipart


def lowpart(t, s):
    om = (PC.app(s, (Z, Z, Z)), Z, Z)
    while t and not lt((t[0], t[1], Z), om): t = t[2]
    return t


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
    c = r; depth = 0; fail = None
    while True:
        cl = C.CL(c)
        if not cl: end = 'nil'; break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b); oT = CT.o(b); s = oM[0]
        if not (lt(B, oM[1]) and lt((V, Z, Z), oM)):
            ok = oT[1] != Z or lhdE(CT.v(b), C.v(b))
            end = 'nn, arg_T(b)=0 %s' % (oT[1] == Z)
            if not ok: fail = 'nn: v_T(b) not ⊴ v_M(b)'
            break
        yT, yM = oT[1], oM[1]
        if high(yT, s) and high(yM, s):
            cnt['hi frame, pre empty %s' % (not pre)] += 1
            if not lt(B, yT): fail = 'hi: B not below arg_T(b)'; end = 'hi'; break
            depth += 1; c = b; continue
        end = 'lo, pre empty %s' % (not pre)
        if hipart(yT, s) != hipart(yM, s): fail = 'lo: high parts differ'
        elif lowpart(yT, s) == Z or lowpart(yM, s) == Z: fail = 'lo: a low part is 0 (T %s, M %s)' % (
            lowpart(yT, s) == Z, lowpart(yM, s) == Z)
        elif lt(hipart(yM, s), B): fail = 'lo: B above the high part'
        break
    cnt['depth %d, end %s' % (depth, end)] += 1
    if fail:
        cnt['FAIL ' + fail] += 1
        ex.append((len(M), str(M), fail, c, depth))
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
