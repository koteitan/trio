"""c1-arg-chain (2026-12-11): the level field of the chain is used only to get v(c) < v_T(b) <-> v(c) < v_M(b) at the
frame where the chain stops (argY3_of_Z), which is automatic when v_T(b) = v_M(b).  At that frame, counts whether
v_T(b) = v_M(b) (T = M.take x), against where P_1(b) is (c / r / other), row 2 of b, and the upgrade target of b
(none / q / c0 / other), whether b is q - 1 or a row-0 ancestor of it; also whether v(c) < v_M(b) and v(c) < v_T(b).  Examples printed.
usage: nice -n 15 python3 probe_x1stopD.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT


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
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    c = r; depth = 0
    while True:
        cl = C.CL(c)
        if not cl: break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b)
        if lt(B, oM[1]) and lt((V, Z, Z), oM):
            c = b; depth += 1; continue
        p = C.e.par(1, b)
        w = 'c' if p == c else 'r' if p == r else 'other'
        k = C.upg(b)
        kk = 'none' if k is None else 'q' if k == q else 'c0' if k == c0 else 'other'
        same = CT.v(b) == C.v(b)
        a = q - 1
        while a is not None and a != b: a = C.e.par(0, a)
        cnt['stop at depth %s; v_T(b) = v_M(b) %s; P1(b) %s; row2(b) %d; upg(b) %s; b = q - 1 or above it %s; v(c) < v_M(b) %s; v(c) < v_T(b) %s' % (
            '0' if depth == 0 else '>=1', same, w, M[b][2], kk, a == b, lt(V, C.v(b)), lt(V, CT.v(b)))] += 1
        if not same and w != 'c' and kk != 'q' and len(ex) < 3:
            ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'c0', c0, 'q', q, 'c', c, 'b', b, 'k', k))
        break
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
