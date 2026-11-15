"""Show the values of one matrix and its expansions: usage: python3 show.py '(0,0,0)(1,1,1)(2,1,1)' NMAX [cols...]"""
import sys, re
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv3_prefix import Ctx, Z
import probe as PL
import trio
import ytosk_eval as Y
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
M = [tuple(map(int, g)) for g in re.findall(r'\((\d+),(\d+),(\d+)\)', sys.argv[1])]
NMAX = int(sys.argv[2]); cols = list(map(int, sys.argv[3:]))
x = len(M) - 1
CA = Ctx(M)
q = CA.e.par(0, x); p = CA.e.par(0, q) if q is not None else None; r = CA.e.par(2, x)
print('A =', mstr(M), 'x=%d q=%s p=%s r=%s' % (x, q, p, r), 'val =', Y.tstr(CA.e.value()))
if not cols: cols = sorted({c for c in (q, p) if c is not None})
for c in cols:
    print('  A: v(%d)=%s   o(%d)=%s  ch=%s CL=%s upg=%s' % (c, Y.tstr(CA.v(c)), c, Y.tstr(CA.o(c)), CA.ch(c), CA.CL(c), CA.upg(c)))
for n in range(2, NMAX + 1):
    N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
    CN = Ctx(N); eta = natT(n - 2)
    print('n=%d N = %s  val = %s' % (n, mstr(N), Y.tstr(CN.e.value())))
    for c in cols:
        print('  N: v(%d)=%s   o(%d)=%s  ch=%s CL=%s upg=%s' % (c, Y.tstr(CN.v(c)), c, Y.tstr(CN.o(c)), CN.ch(c), CN.CL(c), CN.upg(c)))
        print('     fsD v=%s  fsD o=%s  LBv=%s LBo=%s' % (Y.tstr(PL.fsD(CA.v(c), eta)), Y.tstr(PL.fsD(CA.o(c), eta)),
              PL.le(PL.fsD(CA.v(c), eta), CN.v(c)), PL.le(PL.fsD(CA.o(c), eta), CN.o(c))))
    if '-x' in sys.argv or True:
        for c in range(x, len(N)):
            print('     N col %d %s: v=%s o=%s upg=%s' % (c, N[c], Y.tstr(CN.v(c)), Y.tstr(CN.o(c)), CN.upg(c)))
