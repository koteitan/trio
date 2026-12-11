"""c1-lev-t (2026-12-11): the nn0 frames of ArgChZ with row 2 of b nonzero (probe_x1nn0b.py).  There
v(b) = v(c) + ω^(1 + Σ_j bumpTerm(b, j)) with c = P_1(b), b has no counted children, and
bumpTerm(b, j) = ω^(Σ o(children of j)) for a bump child j.  Counted: whether v_T(c) = v_M(c); the number of bump
children of b; for each bump child j whose term changes, whether j is the last child of b, whether the children of j
agree, which children d of j change o (o_T(d) ⊴ o_M(d) or not), whether d is the last child of j, d = q, d an
ancestor of q (row 0), P_1(d) = q.  Also whether Σ o_T(children j) ⊴ Σ o_M(children j) and v_T(b) ⊴ v_M(b).
usage: nice -n 15 python3 probe_x1nn0c.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT, LE


def anc0(C, a, d):
    while d is not None and d > a: d = C.e.par(0, d)
    return d == a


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
    c = r
    while True:
        cl = C.CL(c)
        if not cl: break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b)
        if not (lt(B, oM[1]) and lt((V, Z, Z), oM)):
            if CT.o(b)[1] != Z or M[b][2] == 0: break
            cnt['frames'] += 1
            cnt['P_1(b) = c %s, vT(c) = vM(c) %s, b < q %s, anc0(b, q) %s' % (
                C.e.par(1, b) == c, CT.v(c) == C.v(c), b < q, anc0(C, b, q))] += 1
            kids = C.ch(b)
            bj = [j for j in kids if M[j] == C.e.bump(b)]
            cnt['bump children of b: %d, kidsT = kidsM %s' % (len(bj), CT.ch(b) == kids)] += 1
            for j in bj:
                if CT.bumpTerm(b, j) == C.bumpTerm(b, j): continue
                kj = C.ch(j); kjT = CT.ch(j)
                cnt['changed j: last child of b %s, kids agree %s, j = q %s, anc0(j, q) %s' % (
                    j == kids[-1], kjT == kj, j == q, anc0(C, j, q))] += 1
                for d in kjT:
                    if CT.o(d) == C.o(d): continue
                    rel = 'lhdE' if LE.lhd(CT.o(d), C.o(d)) else 'NOT'
                    cnt['changed d: last child of j %s, d = q %s, anc0(d, q) %s, P_1(d) = q %s, o rel %s' % (
                        d == kjT[-1], d == q, anc0(C, d, q), C.e.par(1, d) == q, rel)] += 1
                sT = sumN([CT.o(d) for d in kjT]); sM = sumN([C.o(d) for d in kj])
                cnt['sum o(children j): T lhd M %s' % (sT == sM or LE.lhd(sT, sM))] += 1
            vT, vM = CT.v(b), C.v(b)
            cnt['vT(b) lhd vM(b) %s' % (vT == vM or LE.lhd(vT, vM))] += 1
            if len(ex) < 2: ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'q', q, 'c', c, 'b', b))
            break
        c = b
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
