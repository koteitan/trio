"""The two repaired fields of Inv3V3 on the grafted family (2026-11-16).
  VRA (new vra): at a rewriting frame (k, c) with hi(y) != 0, at every level u in {v(k)} and the path levels of k with
       u <= v(k), every g in comps(u, s): g <= Omega_s, or g <= B, or (u != v(k) and g <= app B Omega_s),
       or g <= a component of v(k) at u.   (B = the state before c; strong at the own level, weak below.)
  FC  (new fc): FrameDomW v(k) B s (H s y) at every rewriting frame (FrameDom only for C >= app B Omega_s).
  OLDV, OLDF: the old strong forms, for comparison.
Matrices: every line M of the file, M[2], M[3], every prefix (length >= 2) of M[2].
usage: nice -n 15 python3 probe_newfields_graft.py graft3_matrices.txt [NPROC] [LIMIT]"""
import sys, os, collections
QN = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f'
sys.path.insert(0, QN)
import graft_weak as GW
from cex_inv import *
from vracopy import frames
from probe_inv3_prefix import split, succ
from multiprocessing import Pool
def check(P):
    C = Ctx(P)
    if not C.ok: return None
    fM, pM = frames(C)
    out = collections.Counter()
    for k in range(len(P)):
        cl = C.CL(k); a = C.v(k)
        for idx, c in enumerate(cl):
            B = C.pre(k, cl[:idx]); s, y, _ = C.o(c)
            if not (lt(B, y) and lt((a, Z, Z), (s, y, Z))): continue
            out['rewriting frames'] += 1
            if split(y, (succ(s), Z, Z))[0] != Z:
                bw = GW.app(B, (s, Z, Z))
                for u in pM[k] | {a}:
                    if lt(a, u): continue
                    ca = comps(u, a)
                    for g in comps(u, s):
                        base = le(g, (s, Z, Z)) or le(g, B) or any(le(g, d) for d in ca)
                        new = base or (u != a and le(g, bw))
                        if not base: out['OLDV fails'] += 1
                        if not new: out['VRA fails'] += 1
            X = H(s, y)
            if not FD.frame_dom(a, B, s, X): out['OLDF fails'] += 1
            if not GW.frame_dom_w(a, B, s, X): out['FC fails'] += 1
    return out
def work(line):
    M = [tuple(c) for c in parse(line.strip())]
    cnt = collections.Counter(); ex = []
    mats = [M] + [[tuple(c) for c in trio.expand([list(c) for c in M], k)] for k in (2, 3)]
    mats += [mats[1][:L] for L in range(2, len(mats[1]))]
    for P in mats:
        r = check(P)
        if r is None: cnt['eval fail'] += 1; continue
        cnt['matrices'] += 1
        for k, v in r.items():
            cnt[k] += v
            if k.endswith('fails') and v: cnt['matrices where ' + k] += 1
        if r['VRA fails'] or r['FC fails']: ex.append((len(P), mstr(P)))
    return cnt, ex
if __name__ == '__main__':
    lines = [l for l in open(sys.argv[1]).read().split('\n') if l.strip()]
    if len(sys.argv) > 3: lines = lines[:int(sys.argv[3])]
    tot = collections.Counter(); best = []
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, lines, chunksize=10):
            tot.update(c); best = sorted(best + e)[:3]
    for k, v in sorted(tot.items()): print(v, k)
    for b in best: print('EX', b)
