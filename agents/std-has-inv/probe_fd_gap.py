"""What prel_tn_dom (V3NodeLhd.lean:937) needs of FrameClosed, at drops of grafted standard matrices (2026-11-16).
At a drop P -> T = P.take x and a frame (k, c) of P (c a counted child of k, B the state before c, a = v_P(k)):
  the old child o_P(c) = psi_s(y) rewrites (B < y, Omega_a < psi_s(y)) and the new child o_T(c) = c' = psi_s'(y') does not
  (not (B < y' and Omega_a < c')).  prel_tn_dom then uses FrameDom a B s (H s y) at every C with app B c' < C <= H s y.
Counted: such frames; those with s' < s (the range below app B Omega_s, which the weak form does not cover);
  NEED = FrameDom on (app B c', H s y];  FULL = the present FrameDom (B < C, Omega_s < C);  WEAK = C >= app B Omega_s.
Matrices as in probe_po_graft.py.   usage: nice -n 15 python3 probe_fd_gap.py graft3_matrices.txt [NPROC] [LIMIT]"""
import sys, os, collections
QN = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f'
sys.path.insert(0, QN)
from cex_inv import *
from lhd_exact import ex_K, meet, tmax, indices
from multiprocessing import Pool
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def fdom_on(a, B, s, lo, X, strict_lo=True):
    """every g in comps(u, B) or comps(u, s), u <= a, is dominated in every C with lo < C <= X (lo <= C if not strict_lo)"""
    if not lt(lo, X) and strict_lo: return True
    us = set([Z]); indices(B, us); indices(s, us); indices(a, us)
    us = [u for u in us if le(u, a)] + [a]
    for u in set(us):
        ga = tmax(comps(u, a))
        for g in set(comps(u, B) + comps(u, s)):
            if le(g, ga) or le(g, lo): continue
            I = meet(((lo, (lo, False)) if not strict_lo else (succ(lo), (X, True))) if False else ((succ(lo) if strict_lo else lo), (X, True)), (None, (g, False)))
            if ex_K(u, g)(I): return False
    return True
def frames_at_drop(P):
    CP = Ctx(P); CT = Ctx(P[:-1])
    if not CP.ok or not CT.ok: return None
    out = collections.Counter(); ex = None
    for k in range(len(P) - 1):
        cl = CP.CL(k); a = CP.v(k)
        clT = CT.CL(k)
        for idx, c in enumerate(cl):
            if c >= len(P) - 1 or idx >= len(clT) or clT[idx] != c: continue
            B = CP.pre(k, cl[:idx])
            if CT.pre(k, clT[:idx]) != B or CT.v(k) != a: continue
            s, y, _ = CP.o(c); c2 = CT.o(c); s2, y2, _ = c2
            if not (lt(B, y) and lt((a, Z, Z), (s, y, Z))): continue
            if lt(B, y2) and lt((a, Z, Z), (s2, y2, Z)): continue
            out['old rewrites, new does not'] += 1
            if not lt(s2, s): continue
            out["  s' < s"] += 1
            X = H(s, y); lo = app(B, c2)
            need = fdom_on(a, B, s, lo, X)
            if not need:
                out["  s' < s: NEED fails"] += 1
                if ex is None: ex = (k, c)
            if not fdom_on(a, B, s, app(B, (s, Z, Z)), X, strict_lo=False): out["  s' < s: WEAK fails"] += 1
    return out, ex
def work(line):
    M = [tuple(c) for c in parse(line.strip())]
    cnt = collections.Counter(); exs = []
    mats = [M] + [[tuple(c) for c in trio.expand([list(c) for c in M], k)] for k in (2, 3)]
    N2 = mats[1]
    mats += [N2[:L] for L in range(2, len(N2))]
    for P in mats:
        if len(P) < 2: continue
        r = frames_at_drop(P)
        if r is None: cnt['eval fail'] += 1; continue
        cnt['drops'] += 1; cnt.update(r[0])
        if r[1]: exs.append((len(P), mstr(P), r[1]))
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
