"""c1-arg-chain (2026-12-11): the frames where the field B_M < arg_T(b) is asked (first frame (r, c0) of case C1 that
rewrites in M, pre nonempty, both arguments of c0 high).  Prints every such matrix with r, c0, q, pre, B, arg_T(c0),
arg_M(c0), and the chain below c0 in T (column, v_T, arg_T, whether the frame rewrites in T).  Counts the shape
"B = psi_sigma(beta) + ..., the first summand of arg_T(c0) is psi_sigma(y) with beta < y" (same subscript, bigger
argument) and whether sigma is v(d) for the last d of pre.
usage: nice -n 15 python3 probe_x1ttB2.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT, high, low, T


def mstr(M): return ''.join('(%d,%d,%d)' % t for t in M)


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
    if not clM or clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    pre = clM[:-1]; b = clM[-1]
    if not pre: return cnt, ex
    V = C.v(r); B = spa(V, sumN([C.o(d) for d in pre]))
    oM = C.o(b); s = oM[0]
    if not (lt(B, oM[1]) and lt((V, Z, Z), oM)): return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    oT = CT.o(b)
    if not (high(oT[1], s) and high(oM[1], s)): return cnt, ex
    yT = oT[1]; d = pre[-1]
    sameSub = bool(B) and bool(yT) and B[0] == yT[0]
    key = 'B < arg_T %s; first summands same subscript %s; B arg < arg_T head arg %s; subscript = v(last pre) %s; B single %s; B = psi_sigma(0) %s' % (
        lt(B, yT), sameSub, sameSub and lt(B[1], yT[1]), bool(B) and B[0] == C.v(d), bool(B) and B[2] == Z,
        bool(B) and B[1] == Z)
    cnt[key] += 1
    chain = []; c = b
    while True:
        cl = CT.CL(c)
        if not cl: chain.append((c, 'nil')); break
        pr = cl[:-1]; bb = cl[-1]; BB = spa(CT.v(c), sumN([CT.o(e) for e in pr]))
        ob = CT.o(bb); trig = lt(BB, ob[1]) and lt((CT.v(c), Z, Z), ob)
        chain.append((c, bb, 'tt' if trig else 'nn', 'pre', pr, 'v(b)', T(CT.v(bb)), 'arg(b)', T(ob[1])))
        if not trig: break
        c = bb
    ex.append((len(M), mstr(M), 'r', r, 'c0', b, 'q', q, 'pre', pre, 'v(pre)', [T(C.v(e)) for e in pre],
               'arg(pre)', [T(C.o(e)[1]) for e in pre], 'B', T(B), 'argT', T(yT), 'argM', T(oM[1]), 's', T(s), 'chainT', chain))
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
    for e in sorted(exs, key=lambda e: (e[0], e[1])): print('EX', e)
