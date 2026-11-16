"""The field vs (VSmallF, V3DropMain.lean:27) of Inv3V3 on grafted standard matrices (2026-11-16).
At every frame (i, c) (c a counted child of i, B the state before c): every g in comps(v(i), v(c)) is
  STRONG: g <= Omega_{v(c)} or g <= B          (the present field)
  WEAK  : g <= Omega_{v(c)} or g <= B + Omega_{v(c)}   (app B (psi (v c) z z))
Matrices: every line M of the file, M[2], M[3], and every prefix (length >= 2) of M[2].
usage: nice -n 15 python3 probe_vsf_graft.py graft3_matrices.txt [NPROC] [LIMIT]"""
import sys, os, collections
QN = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f'
sys.path.insert(0, QN)
from cex_inv import *
from multiprocessing import Pool
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def check(P):
    C = Ctx(P)
    if not C.ok: return None
    st = wk = n = 0; ex = None
    for i in range(len(P)):
        cl = C.CL(i); a = C.v(i)
        for idx, c in enumerate(cl):
            B = C.pre(i, cl[:idx]); vc = C.v(c); om = (vc, Z, Z); bw = app(B, om)
            for g in comps(a, vc):
                n += 1
                if not (le(g, om) or le(g, B)):
                    st += 1
                    if ex is None: ex = (i, c)
                    if not (le(g, om) or le(g, bw)): wk += 1
    return n, st, wk, ex
def work(line):
    M = [tuple(c) for c in parse(line.strip())]
    cnt = collections.Counter(); exs = []
    mats = [('M', M)] + [('M[%d]' % k, [tuple(c) for c in trio.expand([list(c) for c in M], k)]) for k in (2, 3)]
    N2 = mats[1][1]
    mats += [('prefix', N2[:L]) for L in range(2, len(N2))]
    for tag, P in mats:
        r = check(P)
        if r is None: cnt['eval fail'] += 1; continue
        n, st, wk, ex = r
        cnt['matrices'] += 1; cnt['components'] += n
        if st: cnt['matrices with a STRONG failure'] += 1; exs.append((len(P), mstr(P), tag, ex))
        if wk: cnt['matrices with a WEAK failure'] += 1
    return cnt, exs
if __name__ == '__main__':
    lines = [l for l in open(sys.argv[1]).read().split('\n') if l.strip()]
    if len(sys.argv) > 3: lines = lines[:int(sys.argv[3])]
    tot = collections.Counter(); best = []
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, lines, chunksize=10):
            tot.update(c); best = sorted(best + e)[:3]
    for k, v in sorted(tot.items()): print(v, k)
    for b in best: print('EX', b)
