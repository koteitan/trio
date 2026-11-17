"""FDIn (fd-inputs) per rewriting copy frame, strong and weak (2026-11-17). Weak: also g <= sh B + Omega_{f s},\nthe alternative that FrameDomW gives for free (every C of FrameDomW is >= sh B + Omega_{f s}).\nHelpers from fd-inputs/probe_low.py."""

import sys, json, collections, os, random
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, comps
from vracopy import sh, shf
from lhd_exact import indices
import probe_t2vrak as K
import trio, ytosk_eval as Y
from pv2 import load
T = Y.tstr



def keep(ex, key, M, info):
    if key not in ex or len(M) < len(ex[key]['matrix']): ex[key] = dict(matrix=M, **info)

def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))


def measure(matrix):
    """FDIn (fields 1, 2) per rewriting copy frame, strong and with the alternative of FrameDomW."""
    M = [tuple(c) for c in matrix]; cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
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
            if not K.le1(CP, r, i): continue
            cl = CP.CL(i); a = CP.v(i); fa = shf(V, V2, a)
            for idx, c in enumerate(cl):
                s, y, tail = CP.o(c)
                if tail != Z or not lt(V, s): continue
                B = CP.pre(i, cl[:idx])
                if not (lt(B, y) and lt((a, Z, Z), (s, y, Z))): continue
                cnt['rewriting frames'] += 1
                fs = shf(V, V2, s); sB = sh(V, V2, B); wb = app(sB, (fs, Z, Z))
                us = {Z}
                for t in (V2, fa, V): indices(t, us)
                for u in us:
                    if lt(fa, u): continue
                    cfa = comps(u, fa)
                    ok = lambda g: le(g, (fa, Z, Z)) or any(le(g, e) for e in cfa)
                    okW = lambda g: ok(g) or le(g, wb)
                    for g in comps(u, V2):
                        cnt['f1 comps'] += 1
                        if not ok(g): cnt['f1 strong fails'] += 1
                        if not okW(g):
                            cnt['f1 W fails'] += 1; keep(ex, 'f1 W fails', M, dict(n=n, i=i, c=c))
                    if lt(V, u): continue
                    cv2 = comps(u, V2)
                    for d in comps(u, V):
                        if d in cv2: continue
                        cnt['f2 comps (not in V\')'] += 1
                        if not ok(d): cnt['f2 strong fails'] += 1
                        if not okW(d):
                            cnt['f2 W fails'] += 1; keep(ex, 'f2 W fails', M, dict(n=n, i=i, c=c))
    return cnt, ex
