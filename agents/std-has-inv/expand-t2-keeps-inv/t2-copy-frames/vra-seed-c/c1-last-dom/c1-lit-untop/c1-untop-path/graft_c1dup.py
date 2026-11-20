"""c1-untop-path (2026-11-20): grafts for C1UntopPath, after the C2 analogue was found false by grafting.  For each C1 matrix
M with an untopped c0 (from probe_untop_chain.py's third argument), T = M.take x: (a) the subtree of c0 in T copied once and
twice just before c0; (b) the subtree of every column t on the row-0 path from c0 down to q - 1 copied once just before t.
Kept: standard (yaBMS bms -s) and below SRO; probe_untop_chain.py selects the C1 matrices with an untopped c0 itself.
usage: nice -n 15 python3 graft_c1dup.py IN.pkl OUT.pkl"""
import sys, pickle, subprocess, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def subtree_end(C, t, L):
    e = t + 1
    while e < L:
        i = e
        while i is not None and i > t: i = C.e.par(0, i)
        if i != t: break
        e += 1
    return e
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    cands = set()
    for M in data:
        M = [tuple(c) for c in M]
        x = len(M) - 1
        C = Ctx(M); CT = Ctx(M[:x])
        r = C.e.par(2, x); q = C.e.par(0, x)
        clT = CT.CL(r)
        if not clT: continue
        c0 = clT[-1]
        e0 = subtree_end(CT, c0, x)
        S = M[c0:e0]
        cands.add(tuple(M[:c0] + S + M[c0:])); cands.add(tuple(M[:c0] + S + S + M[c0:]))
        i = q - 1; path = []
        while i is not None and i > c0: path.append(i); i = CT.e.par(0, i)
        if i != c0: continue
        for t in path:
            e = subtree_end(CT, t, x)
            cands.add(tuple(M[:t] + M[t:e] + M[t:]))
    keep = []
    for Mn in sorted(cands, key=len):
        if len(Mn) > 40 or not list(Mn) < SROT: continue
        if subprocess.run([BMS, '-s', ms(Mn)], capture_output=True, text=True).stdout.strip() != '1': continue
        keep.append(list(Mn))
    pickle.dump(keep, open(sys.argv[2], 'wb'))
    print('source matrices', len(data), 'candidates', len(cands), 'kept (standard, below SRO)', len(keep))
    print('exit=0')
