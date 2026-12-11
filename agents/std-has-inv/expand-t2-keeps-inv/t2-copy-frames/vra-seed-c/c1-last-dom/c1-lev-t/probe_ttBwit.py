"""c1-arg-chain (2026-12-11): which column carries the first subscript sigma_T of arg_T(c0) at the frames of the field
B < arg_T(c0) (B = Omega_{v(d)}).  For each matrix with the premise: the columns e of T with v_T(e) = sigma_T (the
first one under c0, if any), and for d and for e: the last child of the last bump child and where it upgrades to
(relative to c0: c0 / an ancestor of c0 / between d and c0 / other); whether v(d) = v_T(e) or v(d) < v_T(e).
With a third argument D: the case (a/b) or (c) of probe_ttBcls.py against whether e keeps its value (v_T(e) = v_M(e)) and
whether v_M(e) = sigma_M.
With P: in the case (c), the row-1 parent of e against v(d), and the bump term of e in T against v(d).
With S: in the case (c), the lists of nonzero bump terms of d (in M) and of e (in T and in M), where they first differ.
usage: nice -n 15 python3 probe_ttBwit.py SET.pkl [NPROC [D|P|S]]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, T
from probe_x1ttB2 import measure as premise, mstr


def bumpchain(C, M, e):
    bj = [j for j in C.ch(e) if M[j] == C.e.bump(e)]
    if not bj or not C.ch(bj[-1]): return None, None
    k = C.ch(bj[-1])[-1]
    return k, C.upg(k)


def anc(C, a, b):
    while b is not None and b > a: b = C.e.par(0, b)
    return b == a


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    c0f, _ = premise(M)
    if not c0f: return cnt, ex
    x = len(M) - 1; C = Ctx(M); CT = Ctx(M[:x])
    r = C.e.par(2, x); cl = C.CL(r); d = cl[-2]; c0 = cl[-1]
    sT = CT.o(c0)[1][0]
    es = [e for e in range(c0, x) if anc(CT, c0, e) and CT.v(e) == sT]
    def rel(u):
        if u is None: return 'none'
        if u == c0: return 'c0'
        if anc(C, u, c0): return 'ancestor of c0'
        if d < u < c0: return 'between d and c0'
        if anc(C, c0, u): return 'under c0'
        return 'other'
    kd, ud = bumpchain(C, M, d)
    if es:
        e = es[0]; ke, ue = bumpchain(CT, M[:x], e)
        vd = C.v(d); ve = CT.v(e)
        sM = C.o(c0)[1][0]
        case = '(a/b) sigma_T = sigma_M' if sT == sM else '(c) sigma_T < sigma_M'
        if len(sys.argv) > 3 and sys.argv[3] == 'P' and sT != sM:
            p = C.e.par(1, e)
            vp = C.v(p) if p is not None else Z
            vpT = CT.v(p) if p is not None else Z
            key = '(c): row 2 of e %d; P_1(e) keeps its value %s; v(d) %s v_M(P_1 e); v(d) %s bumpW_T(e)' % (
                M[e][2], vp == vpT, 'eq' if vd == vp else ('lt' if lt(vd, vp) else 'gt'),
                ('eq' if vd == CT.bumpW(e) else ('lt' if lt(vd, CT.bumpW(e)) else 'gt')) if M[e][2] else '-')
        elif len(sys.argv) > 3 and sys.argv[3] == 'S' and sT != sM:
            def bts(Cx, i): return [t for t in (Cx.bumpTerm(i, j) for j in Cx.ch(i)) if t != Z]
            bd, beT, beM = bts(C, d), bts(CT, e), bts(C, e)
            k = 0
            while k < min(len(bd), len(beT)) and bd[k] == beT[k]: k += 1
            if k == len(bd) and k == len(beT): pos = 'equal lists'
            elif k == len(bd): pos = 'd a proper prefix of e_T'
            elif k == len(beT): pos = 'e_T a proper prefix of d'
            else: pos = 'differ at %s (of d %d, e_T %d, e_M %d), d %s e_T there, d %s e_M there, the e_T, e_M terms differ there %s' % (
                'the last of e_T' if k == len(beT) - 1 else 'an earlier one', len(bd), len(beT), len(beM),
                'lt' if lt(bd[k], beT[k]) else 'gt', ('lt' if lt(bd[k], beM[k]) else ('eq' if bd[k] == beM[k] else 'gt')) if k < len(beM) else '-',
                k < len(beM) and beT[k] != beM[k])
            key = '(c) bump terms: %s' % pos
        elif len(sys.argv) > 3 and sys.argv[3] in ('P', 'S'):
            return cnt, ex
        elif len(sys.argv) > 3 and sys.argv[3] == 'D':
            key = '%s; v_T(e) = v_M(e) %s; v_M(e) = sigma_M %s' % (case, CT.v(e) == C.v(e), C.v(e) == sM)
        else:
            key = 'e under c0 with v_T(e) = sigma_T: yes; d: last bump grandchild upgrades to %s; e: to %s; v(d) %s v_T(e); col e = col d %s' % (
                rel(ud), rel(ue), 'eq' if vd == ve else ('lt' if lt(vd, ve) else 'gt'), M[e] == M[d])
    else:
        key = 'e under c0 with v_T(e) = sigma_T: no; d: last bump grandchild upgrades to %s' % rel(ud)
    cnt[key] += 1
    if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), 'd', d, 'c0', c0, 'e', es[:1], 'sigma_T', T(sT))
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = {}
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=50):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k in sorted(exs): print('EX', exs[k])
