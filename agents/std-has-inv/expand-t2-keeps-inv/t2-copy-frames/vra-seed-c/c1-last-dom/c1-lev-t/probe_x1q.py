"""c1-lev-t (2026-12-11): the value of q = P_0(x) in T = M.take x and in M, case C1.  Counted: whether x is the bump
child of q; whether row 2 of q is nonzero; whether P_1(q) = r and v_T(P_1 q) = v_M(P_1 q); whether the children of q
in M are those in T followed by x; whether every bump term of q at a child j < x is the same in T and M; and
v_T(q) ⊴ v_M(q) (exact lhd of tools/lhd_exact.py).
usage: nice -n 15 python3 probe_x1q.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
import probe_x1chain as PC
from probe_x1chain import Ctx, Z, lt, SROT, LE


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
    p1 = C.e.par(1, q)
    kidsM = C.ch(q); kidsT = CT.ch(q)
    bt = all(CT.bumpTerm(q, j) == C.bumpTerm(q, j) for j in kidsT)
    vT, vM = CT.v(q), C.v(q)
    rel = 'eq' if vT == vM else ('lhd' if LE.lhd(vT, vM) else 'NOT')
    key = ('x bump %s; row2(q) %s; P1(q)=r %s; vT(P1 q)=vM %s; kidsM = kidsT+[x] %s; bump terms same %s; '
           'vT(q) vs vM(q) %s') % (M[x] == C.e.bump(q), M[q][2], p1 == r,
                                  p1 is not None and CT.v(p1) == C.v(p1), kidsM == kidsT + [x], bt, rel)
    cnt[key] += 1
    if (not bt or rel == 'NOT') and len(ex) < 2: ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), r, q))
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
    for e in sorted(exs)[:4]: print('EX', e)
