"""Candidate weak forms of the fields VSmallRAll and FrameClosed, measured at every rewriting frame of the expansions
M[2], M[3] of the grafted standard matrices of graft3_matrices.txt (where the present forms fail).
At a rewriting frame (k, Lc, c): a = v(k), pre = the state before c, o(c) = psi_s(y), X = H s y.
  VW : (hi(y) != 0) at every level u <= a of k, every g in comps(u, s):
       g <= Omega_s  or  g <= pre + Omega_s  or  below a component of a at u
  FW : FrameDom a pre s X with C restricted to pre + Omega_s <= C <= X  (exact, with the helpers of tools/lhd_exact.py):
       for every cut u <= a and g in comps(u, pre) or comps(u, s): g <= d for some d in C :: comps(u, C) ++ comps(u, a)
Both follow from the present forms.  Counted per matrix: violations of the present forms (old) and of the weak forms.
usage: python3 graft_weak.py graft3_matrices.txt"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cex_inv as CI
from cex_inv import *
from lhd_exact import tmax, ex_K, indices, meet
from qnshow import parse
from probe_inv3_prefix import split, succ
from multiprocessing import Pool
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def frame_dom_w(a, B, s, X):
    lo = app(B, (s, Z, Z))
    if not le(lo, X): return True
    us = set([Z]); indices(B, us); indices(s, us); indices(a, us)
    us = [u for u in us if le(u, a)] + [a]
    for u in set(us):
        ga = tmax(comps(u, a))
        for g in set(comps(u, B) + comps(u, s)):
            if le(g, ga) or le(g, lo): continue
            I = meet((lo, (X, True)), (None, (g, False)))
            if ex_K(u, g)(I): return False
    return True
def check_w(M):
    C = Ctx(M)
    if not C.ok: return None
    fM, pM = frames(C)
    vw = fw = old_v = old_f = 0
    for k in range(len(M)):
        cl = C.CL(k); a = C.v(k)
        for idx, c in enumerate(cl):
            B = C.pre(k, cl[:idx]); cv = C.o(c); s, y, _ = cv
            if not (lt(B, y) and lt((a, Z, Z), (s, y, Z))): continue
            if split(y, (succ(s), Z, Z))[0] != Z:
                bound = app(B, (s, Z, Z))
                for u in pM[k] | {a}:
                    if lt(a, u): continue
                    ca = comps(u, a)
                    for g in comps(u, s):
                        o_ = le(g, (s, Z, Z)) or le(g, B) or any(le(g, d) for d in ca)
                        w_ = le(g, (s, Z, Z)) or le(g, bound) or any(le(g, d) for d in ca)
                        if not o_: old_v += 1
                        if not w_: vw += 1
            X = CI.H(s, y)
            if not FD.frame_dom(a, B, s, X): old_f += 1
            if not frame_dom_w(a, B, s, X): fw += 1
    return old_v, vw, old_f, fw
def work(line):
    M = parse(line.strip()); cnt = collections.Counter(); ex = {}
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        r = check_w(N)
        if r is None: cnt['eval fail'] += 1; continue
        cnt['expansions'] += 1
        if r[0]: cnt['VSmallRAll (present form) violated'] += 1
        if r[1]: cnt['VW violated'] += 1; ex.setdefault('VW', (len(N), line.strip(), n))
        if r[2]: cnt['FrameClosed (present form) violated'] += 1
        if r[3]: cnt['FW violated'] += 1; ex.setdefault('FW', (len(N), line.strip(), n))
    return cnt, ex
if __name__ == '__main__':
    lines = [l for l in open(sys.argv[1]).read().split('\n') if l.strip()]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for c, e in pool.imap_unordered(work, lines, chunksize=25):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
