"""The residual hFD = T2CopyK FDshAt in its repaired form, on the grafted family (2026-11-17).
FDshAt V V' a Lv cv (V3T2VSFC.lean): at a copy frame of P = M[n-1] (n = 2, 3; i >= r, le1 P r i, counted child c,
B = the state before c, cv = o(c) = psi(s, y)), if V < s, the frame of P rewrites (B < y, Omega_a < psi(s, y)) and
FrameDomW a B s (H s y), then FrameDomW (f a) (sh B) (f s) (H (f s) (sh y)), with f = shf V V', V = v_P(r),
V' = v_N(r + L).  FrameDomW is decided by graft_weak.frame_dom_w (as in probe_newfields_graft.py).
Frames as in probe_vdu_graft.py.
usage: nice -n 15 python3 probe_fdsh_graft.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
QN = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f'
for p in [QN, '/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
import graft_weak as GW
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, comps, split, succ
from cex_inv import H
from vracopy import sh, shf
import probe_t2vra_esc as E
import trio
from multiprocessing import Pool
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def measure(M):
    M = [list(c) for c in M]; cnt = collections.Counter(); ex = None
    x = len(M) - 1
    if x < 1 or M[x][2] == 0 or not [tuple(c) for c in M] < [tuple(c) for c in SRO]: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None: return cnt, ex
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        V = CP.v(r); V2 = CN.v(r + L)
        for i in range(r, len(P)):
            if not E.le1(CP, r, i): continue
            cl = CP.CL(i); a = CP.v(i)
            for idx, c in enumerate(cl):
                B = CP.pre(i, cl[:idx]); s, y, _ = CP.o(c)
                cnt['copy frames'] += 1
                if not lt(V, s): continue
                if not (lt(B, y) and lt((a, Z, Z), (s, y, Z))): continue
                cnt['copy frames with V < s that rewrite in P'] += 1
                if not GW.frame_dom_w(a, B, s, H(s, y)):
                    cnt['premise FrameDomW fails (FDshAt holds vacuously)'] += 1; continue
                fa, sB, fs, sy = shf(V, V2, a), sh(V, V2, B), shf(V, V2, s), sh(V, V2, y)
                if GW.frame_dom_w(fa, sB, fs, H(fs, sy)): continue
                cnt['FDshAt fails'] += 1
                if ex is None: ex = (len(M), ms(M), n, i, c)
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = []
    for M in batch:
        c, e = measure(M); tot.update(c)
        if e: exs.append(e)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = []
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c); best = sorted(best + e)[:3]
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for b in best: print('EX', b)
