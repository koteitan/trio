"""Common imports for the t0-seeds / t0-absorb probes (2026-11-15, agent T0)."""
import sys, os, json, collections, random, subprocess
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    if p not in sys.path: sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, W2, lt, le, isOT, sumN, summ, app, succ, split, comps
import ytosk_eval as Y
import trio
from lhd_exact import lhd, lhdE
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def std(M):
    r = subprocess.run([BMS, '-s', mstr(M)], capture_output=True, text=True)
    return r.stdout.strip() == '1'
def expand(M, n): return [tuple(q) for q in trio.expand([list(q) for q in M], n)]
def tstr(t):
    try: return Y.tstr(t)
    except Exception: return str(t)
def omega(t): return Y.omega(t)
def abs_windows(C, CN, i):
    """The summands q of v(P_1 i) in the window of AbsAt at i: omega^2 <= q, W_N <= q < W_M."""
    WM, WN = C.bumpW(i), CN.bumpW(i)
    return [(q, WM) for q in summ(C.vOpt1(i)) if not lt(q, W2) and not lt(q, WN) and lt(q, WM)]
