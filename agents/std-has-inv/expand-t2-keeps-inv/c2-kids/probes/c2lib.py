"""Helpers for the C2 probes: parse a matrix string, standardness by yaBMS, the C2 frame of a matrix, and the two
fields of T2C2Kids6 at n = 2, 3."""
import sys, os, re, subprocess
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv3_prefix import Ctx, Z, lt, le
import trio
import ytosk_eval as Y
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
SRO = [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0)]
def parse(s): return [tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)', s)]
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def std(M):
    r = subprocess.run([BMS, '-s', mstr(M)], capture_output=True, text=True)
    return r.stdout.strip() == '1'
def anc0(C, a, i):
    while i is not None and i > a: i = C.e.par(0, i)
    return i == a
def c2frame(M, C=None):
    """Return dict(r, q, x, c0, Lc0, up, len1) if M is a C2 frame (t = 2, q != r, q not the last counted child of r,
    upg(x-1) != none, CL M r nonempty), else None."""
    x = len(M) - 1
    if x < 2 or M[x][2] != 1: return None
    C = C or Ctx(M)
    if not C.ok: return None
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return None
    cl = C.CL(r)
    if cl and cl[-1] == q: return None
    if C.upg(x - 1) is None: return None
    if not cl: return dict(r=r, q=q, x=x, c0=None, C=C)
    c0 = cl[-1]; w = q - 1
    len1 = (C.e.par(0, w) == c0 and C.ch(w) == [] and C.upg(w) == q and bool(C.CL(c0)) and C.CL(c0)[-1] == w)
    return dict(r=r, q=q, x=x, c0=c0, Lc0=cl[:-1], up=(C.upg(c0 - 1) == c0), len1=len1, C=C)
def fields(M, fr, ns=(2, 3)):
    """[(n, field1 ok, field2 ok or None)]"""
    C = fr['C']; c0 = fr['c0']; out = []
    for n in ns:
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: out.append((n, None, None)); continue
        f1 = all(CN.o(d) == C.o(d) for d in fr['Lc0'])
        f2 = None
        if C.CL(c0):
            oN, oM = CN.o(c0), C.o(c0)
            if oN[1] != Z: f2 = (oM[0] == oN[0] and le(oN[1], oM[1]))
        out.append((n, f1, f2))
    return out
