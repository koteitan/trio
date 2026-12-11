"""c1-arg-chain (2026-12-11): q against c0 (the last counted child of r) in case C1, behind v(q) <= v(c0).  Counted:
col(q) against col(c0) (equal / below), whether q is the next child of r after c0, row 2 of c0, P_1(c0) = r, and
v(q) against v(c0) (equal / below); in T = M.take x as well; and the structural level field of ArgChZ3 (V3C1ArgZ3)
at the last frame of the chain, and its narrower form P_1(b) = c or (row 2 of b is 0 and P_1(b) = r); examples printed.
usage: nice -n 15 python3 probe_qc0.py SET.pkl [NPROC]"""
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
    kids = C.ch(r)
    nxt = kids[kids.index(c0) + 1] if kids.index(c0) + 1 < len(kids) else None
    vq, vc = C.v(q), C.v(c0)
    key = 'col q = col c0 %s; q next after c0 %s; row2(c0) %d; P1(c0)=r %s; v(q) %s v(c0); in T v(q) %s v(c0)' % (
        M[q] == M[c0], nxt == q, M[c0][2], C.e.par(1, c0) == r,
        '=' if vq == vc else '<' if lt(vq, vc) else '>',
        '=' if CT.v(q) == CT.v(c0) else '<' if lt(CT.v(q), CT.v(c0)) else '>')
    cnt[key] += 1
    # the structural level field of ArgChZ3 at the last frame of the chain
    def anc0(a, b):
        while b is not None:
            if a == b: return True
            b = C.e.par(0, b)
        return False
    c = r
    while True:
        cl = C.CL(c)
        if not cl: break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b)
        if not (lt(B, oM[1]) and lt((V, Z, Z), oM)):
            k = C.upg(b)
            ok = C.e.par(1, b) == c or (M[b][2] == 0 and anc0(c0, c) and
                                         (k is None or k == q or (anc0(c0, k) and anc0(k, c))))
            cnt['ArgChZ3 level field at the last frame %s' % ok] += 1
            ok4 = C.e.par(1, b) == c or (M[b][2] == 0 and C.e.par(1, b) == r)
            cnt['P1(b) = c or (row2(b) = 0 and P1(b) = r) at the last frame %s' % ok4] += 1
            if not ok4 and len(ex) < 4: ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'P1', c, b, C.e.par(1, b)))
            if not ok and len(ex) < 4: ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'FIELD', c, b, k))
            break
        c = b
    if len(ex) < 2 and M[q] != M[c0]:
        ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'c0', c0, 'q', q))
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
