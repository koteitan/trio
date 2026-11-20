"""c2-chain-path (2026-11-20): more grafts for the leaf C2ChainPathR11.  For each C2 matrix M (c0 the last counted child of r):
(a) the subtree of c0 (columns c0 .. q - 1) copied twice before c0; (b) for every column t on the row-0 path from c0 down to q - 1
(t > c0), the subtree of t copied once just before t (t gets an earlier sibling with the same shape).
Kept: standard (yaBMS bms -s), below SRO, case C2.  usage: nice -n 15 python3 graft_pathdup.py OUT.json file.json [...]"""
import sys, os, json, subprocess
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
from probe_inv2 import SRO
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
    out_path = sys.argv[1]; mats = []; seen = set()
    for f in sys.argv[2:]:
        for m in json.load(open(f)):
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            kk = tuple(map(tuple, m))
            if kk not in seen: seen.add(kk); mats.append(kk)
    cands = set()
    for M in mats:
        M = [tuple(c) for c in M]
        fr = PR.c2(M)
        if fr is None: continue
        C, r, q, Lc0, c0 = fr
        S = M[c0:q]
        cands.add(tuple(M[:c0] + S + S + M[c0:]))
        i = q - 1; path = []
        while i is not None and i > c0: path.append(i); i = C.e.par(0, i)
        if i != c0: continue
        for t in path:
            e = subtree_end(C, t, len(M))
            cands.add(tuple(M[:t] + M[t:e] + M[t:]))
    cands = {c for c in cands if len(c) <= 70 and c not in seen}
    keep = []
    for Mn in sorted(cands, key=len):
        if not list(Mn) < SROT: continue
        if subprocess.run([BMS, '-s', ms(Mn)], capture_output=True, text=True).stdout.strip() != '1': continue
        if PR.c2(list(Mn)) is None: continue
        keep.append([list(c) for c in Mn])
    json.dump(keep, open(out_path, 'w'))
    print('source matrices', len(mats), 'candidates', len(cands), 'kept (standard, below SRO, C2)', len(keep))
    print('exit=0')
