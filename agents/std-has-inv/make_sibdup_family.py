"""std-has-inv (2026-11-20): a family of standard matrices with duplicated siblings, after two C2 leaves were found false by
this kind of graft.  For each matrix M of IN.pkl and each column t > 0, the subtree of t (row 0) is copied just before t, so t
gets an earlier sibling with the same shape.  Kept: standard (yaBMS bms -s), below SRO, at most LMAX columns, not in IN.pkl.
usage: nice -n 15 python3 make_sibdup_family.py IN.pkl OUT.pkl [LMAX]"""
import sys, os, pickle, subprocess
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
SROT = tuple(tuple(c) for c in SRO)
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
    data = pickle.load(open(sys.argv[1], 'rb')); lmax = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    seen = set(tuple(tuple(c) for c in M) for M in data)
    cands = set()
    for M in data:
        M = [tuple(c) for c in M]
        C = Ctx(M)
        for t in range(1, len(M)):
            e = subtree_end(C, t, len(M))
            Mn = tuple(M[:t] + M[t:e] + M[t:])
            if len(Mn) <= lmax and Mn < SROT and Mn not in seen: cands.add(Mn)
    keep = []
    for Mn in sorted(cands):
        if subprocess.run([BMS, '-s', ms(Mn)], capture_output=True, text=True).stdout.strip() == '1':
            keep.append([list(c) for c in Mn])
    pickle.dump(keep, open(sys.argv[2], 'wb'))
    print('source', len(data), 'candidates', len(cands), 'kept (standard)', len(keep))
    print('exit=0')
