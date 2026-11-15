"""Shared helpers for the probes of v-dom and kag-prefix (agent CpV, 2026-11-15).
Evaluator Ctx, expansion trio.expand, set loader pv2.load: the same imports as tmp/claude/measure_vdu.py."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tmp/claude', R + '/tools', R + '/tmp/ytosk-handoff/probes/t2-1016b',
          R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, isOT, summ, app, last, sumN
from vracopy import sh, shf, frames
import trio, ytosk_eval as Y
from pv2 import load
T = Y.tstr
SETS = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
BIG = ('std_b', 'expPt2', 'ext2n2', 'ext2', 't2ext', 'graftA3', 'graftQ3')


def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)


def le1(C, r, i):
    t = i
    while t is not None and t > r: t = C.e.par(1, t)
    return t == r


def compsA(V, u, t):
    """compsAN (V3T2VRAK.lean) with enough fuel: the components at moving positions."""
    out = []
    while t:
        s0, y, c = t
        if not lt(s0, u) and lt(V, s0):
            out.append(y); out += compsA(V, u, y); out += compsA(V, u, Y.sub(s0, V))
        t = c
    return out


def t2ctx(matrix):
    """(M, x, r, L, C) for a t = 2 matrix below SRO, else None."""
    M = [tuple(c) for c in matrix]
    if not M < SRO: return None
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return None
    C = Ctx(M)
    if not C.ok: return None
    r = C.e.par(2, x)
    if r is None: return None
    return M, x, r, x - r, C


def copy_frames(M, r, L, n):
    """Yields (CN, CP, V, V2, i, a, cl, idx, c, B, levels) over the guarded copy frames of P = M[n-1]
    exactly as T2VRAK quantifies them: r <= i, le1 P r i, CL P i = Lc ++ c :: R, u in LevAt P i with u <= V."""
    N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
    P = [tuple(c) for c in trio.expand([list(c) for c in M], n - 1)]
    CN, CP = Ctx(N), Ctx(P)
    if not (CN.ok and CP.ok): return
    _, pP = frames(CP)
    V = CP.v(r); V2 = CN.v(r + L)
    for i in range(r, len(P)):
        if not le1(CP, r, i): continue
        cl = CP.CL(i); a = CP.v(i)
        us = [u for u in pP[i] | {a} if le(u, V)]
        for idx, c in enumerate(cl):
            B = CP.pre(i, cl[:idx])
            yield CN, CP, V, V2, i, a, cl, idx, c, B, us


def run(measure, names=None, cap=None, nproc=None):
    """Run measure over the sets (all 86 unless names are given), a random sample of CAP matrices per set (seed 11)."""
    from multiprocessing import Pool
    cap = int(os.environ.get('CAP', '0')) if cap is None else cap
    nproc = int(os.environ.get('NPROC', '2')) if nproc is None else nproc
    names = names if names is not None else sys.argv[1:]
    sets = [f for f in SETS if not names or f.split('/')[-1].replace('.pkl', '') in names]
    tot = collections.Counter(); exs = {}
    with Pool(nproc) as pool:
        for f in sets:
            data = load(f)
            if cap and len(data) > cap:
                random.seed(11); data = random.sample(list(data), cap)
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print(f.split('/')[-1], len(data), json.dumps(dict(tot), sort_keys=True), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
