"""lb-t2-upg: print the values around q, x-1, x for a given matrix (class upg)."""
import sys
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv3_prefix import Ctx, Z, lt
import probe as PL
import trio, re
import ytosk_eval as Y
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def parse(s): return [tuple(map(int, g.split(','))) for g in re.findall(r'\(([^)]*)\)', s)]
def show(M, ns=(2, 3, 4)):
    x = len(M) - 1; CA = Ctx(M); q = CA.e.par(0, x)
    print('A =', mstr(M), ' x =', x, ' q =', q, ' ch(q) =', CA.ch(q), ' CL(q) =', CA.CL(q))
    print('  v_A(q)   =', Y.tstr(CA.v(q)))
    print('  v_A(x)   =', Y.tstr(CA.v(x)), '  o_A(x) =', Y.tstr(CA.o(x)))
    print('  v_A(x-1) =', Y.tstr(CA.v(x - 1)), '  o_A(x-1) =', Y.tstr(CA.o(x - 1)))
    for c in CA.ch(q): print('   child', c, M[c], 'counted' if CA.counted(q, c) else 'unc', ' o_A =', Y.tstr(CA.o(c)))
    print('  o_A(q)   =', Y.tstr(CA.o(q)))
    for n in ns:
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        print(' n = %d: N = %s' % (n, mstr(N)))
        print('  ch_N(q) =', CN.ch(q), ' CL_N(q) =', CN.CL(q), ' ch_N(x) =', CN.ch(x), ' CL_N(x) =', CN.CL(x))
        print('  v_N(x)   =', Y.tstr(CN.v(x)), '  o_N(x) =', Y.tstr(CN.o(x)))
        print('  v_N(x-1) =', Y.tstr(CN.v(x - 1)), '  o_N(x-1) =', Y.tstr(CN.o(x - 1)))
        for c in CN.ch(q): print('   child', c, N[c], 'counted' if CN.counted(q, c) else 'unc', ' o_N =', Y.tstr(CN.o(c)))
        print('  o_N(q)   =', Y.tstr(CN.o(q)))
        print('  fsD(o_A(q), k) =', Y.tstr(PL.fsD(CA.o(q), natT(n - 2))))
if __name__ == '__main__':
    for s in sys.argv[1:]: show(parse(s))
