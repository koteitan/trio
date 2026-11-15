"""Independent check of the fields VSmallRAll and FrameClosed of Inv3V3 at a matrix, with the existing tools
(tmp/claude/probe_t2vra_esc.qvrat for VSmallRAll, tools/fdom_exact.frame_dom for FrameDom), and the shortest prefix that
violates each.   usage: python3 cex_inv.py '(0,0,0)...' [n]   (n: also check the expansion [n] of the matrix)"""
import sys, os, subprocess
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, isOT
from vracopy import frames
import probe_t2vra_esc as E
import fdom_exact as FD
import ytosk_eval as Y, trio
from qnshow import parse
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def std(M): return subprocess.run([BMS, '-s', mstr(M)], capture_output=True, text=True).stdout.strip() == '1'
def H(s, y):
    t = Y.cut(Y.add(s, ONE), y); return Y.add(t, Y.sub((s, y, Z), (s, t, Z)))
def check(M):
    """the failures of VSmallRAll and FrameClosed at M: lists of (k, c, u or (u, g))"""
    C = Ctx(M)
    if not C.ok: return None
    fM, pM = frames(C)
    vra = []; fc = []
    for k in range(len(M)):
        cl = C.CL(k); a = C.v(k)
        for idx, c in enumerate(cl):
            B = C.pre(k, cl[:idx]); cv = C.o(c); s, y, _ = cv
            for u in pM[k] | {a}:
                if not E.qvrat(a, B, cv, u): vra.append((k, c, Y.tstr(u)))
            if lt(B, y) and lt((a, Z, Z), (s, y, Z)):
                res = FD.frame_dom(a, B, s, H(s, y), why=True)
                if not res[0]: fc.append((k, c, Y.tstr(res[1]), Y.tstr(res[2])))
    return vra, fc
def report(M, name):
    print(name, 'length', len(M), 'standard', std(M), 'below SRO', M < SRO)
    r = check(M)
    if r is None: print('  EVAL FAIL'); return
    print('  VSmallRAll failures:', r[0]); print('  FrameClosed failures:', r[1])
    for j in range(2, len(M) + 1):
        rr = check(M[:j])
        if rr and (rr[0] or rr[1]):
            print('  shortest violating prefix: length', j, 'standard', std(M[:j])); print('   ', mstr(M[:j]))
            print('    VSmallRAll:', rr[0], ' FrameClosed:', rr[1]); break
if __name__ == '__main__':
    M = parse(sys.argv[1])
    report(M, 'M')
    if len(sys.argv) > 2:
        n = int(sys.argv[2])
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        report(N, 'M[%d]' % n)
