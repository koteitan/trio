"""The conclusion PO of the drop lemma on grafted standard matrices (2026-11-16).
For a matrix P with last column x and T = P.take x, at every i < x: the conclusion PO of the drop lemma
(V3DropMain.lean:45) without its Single part:  LhdE o_T(i) o_P(i), or WkOA o_T(i) o_P(i) and (o_P(i) = psi_w(0) or
not LhdE v_T(i) v_P(i)).  WkOA t' t: t' = psi_w'(0), t = psi_w(X), w' < w, 1 <= w', w' standard (V3DropRel.lean:66-70).
LhdE is decided exactly by tools/lhd_exact.lhdE. Also counted: v_T(i) <= v_P(i).
Matrices: every line M of the file, M[2] and M[3] (trio.expand), and every prefix (length >= 2) of M[2].
The grafted set is the one where Inv3V3 fails (VSmallRAll, FrameClosed; agent QN).
usage: nice -n 15 python3 probe_po_graft.py ../std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/graft3_matrices.txt [NPROC]"""
import sys, os, collections
QN = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f'
sys.path.insert(0, QN)
from cex_inv import *          # Ctx, trio, parse, le, lt, mstr (and the paths of the helpers)
from lhd_exact import lhdE
ONE_ = ONE
def wkoa(t2, t):
    return (bool(t2) and bool(t) and t2[1] == () and t2[2] == () and t[2] == () and lt(t2[0], t[0])
            and le(ONE_, t2[0]) and isOT(t2[0]))
def po(oT, oP, vT, vP):
    if lhdE(oT, oP): return True
    return wkoa(oT, oP) and ((oP[1] == ()) or not lhdE(vT, vP))
from multiprocessing import Pool

def drop_check(P):
    """(checked columns, PO failures, v failures, first failure) for the drop of the last column of P"""
    CP = Ctx(P); CT = Ctx(P[:-1])
    if not CP.ok or not CT.ok: return None
    n = npo = vf = 0; ex = None
    for i in range(len(P) - 1):
        n += 1
        oN, oT = CP.o(i), CT.o(i)
        if not po(oT, oN, CT.v(i), CP.v(i)):
            npo += 1
            if ex is None: ex = ('PO', i)
        if not le(CT.v(i), CP.v(i)):
            vf += 1
            if ex is None: ex = ('V', i)
    return n, npo, vf, ex

def work(line):
    M = [tuple(c) for c in parse(line.strip())]
    cnt = collections.Counter(); exs = []
    mats = [('M', M)]
    for k in (2, 3):
        mats.append(('M[%d]' % k, [tuple(c) for c in trio.expand([list(c) for c in M], k)]))
    N2 = mats[1][1]
    for L in range(2, len(N2)):
        mats.append(('prefix', N2[:L]))
    for tag, P in mats:
        if len(P) < 2: continue
        r = drop_check(P)
        if r is None: cnt['eval fail'] += 1; continue
        n, po, vf, ex = r
        cnt['drops'] += 1; cnt['columns'] += n
        if po: cnt['drops with a PO failure'] += 1
        if vf: cnt['drops with v_T > v_P'] += 1
        if ex: exs.append((len(P), mstr(P), tag, ex))
    return cnt, exs

if __name__ == '__main__':
    lines = [l for l in open(sys.argv[1]).read().split('\n') if l.strip()]
    if len(sys.argv) > 3: lines = lines[:int(sys.argv[3])]
    tot = collections.Counter(); best = []
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, lines, chunksize=10):
            tot.update(c); best = sorted(best + e)[:5]
    for k, v in sorted(tot.items()): print(v, k)
    for b in best: print('EX', b)
