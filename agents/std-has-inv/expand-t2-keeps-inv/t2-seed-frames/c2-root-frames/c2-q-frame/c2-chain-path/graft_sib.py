"""c2-chain-path (2026-11-20): C2 matrices with siblings on the bump links of the path.  The 9 C2 sets have, at every bump link
a -> j -> c, exactly one child of a and one child of j.  For each C2 matrix M and each bump link of its path, two candidates:
duplicate the subtree of j just before j (a gets two bump children), and duplicate the subtree of c just before c (j gets two
children).  Kept: standard (yaBMS bms -s), below SRO, case C2 with a path.  Output: a json list of matrices.
usage: nice -n 15 python3 graft_sib.py OUT.json file.json [...]"""
import sys, os, json, subprocess
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..'))
sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
from probe_inv2 import SRO
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def subtree_end(C, i, L):
    e = i + 1
    while e < L and C.e.par(0, e) is not None and anc(C, i, e): e += 1
    return e
def anc(C, i, e):
    while e is not None and e > i: e = C.e.par(0, e)
    return e == i
def bumplinks(M):
    fr = PR.c2(M)
    if fr is None: return None, []
    C, r, q, Lc0, c0 = fr
    k = q - 1; path = []; i = k
    while i is not None and i != c0 and i > r: path.append(i); i = C.e.par(0, i)
    if i != c0 or c0 == k: return C, []
    path = [c0] + path[::-1]; pos = 0; out = []
    while pos < len(path) - 1:
        a, b = path[pos], path[pos + 1]
        if C.CL(a) and C.CL(a)[-1] == b: pos += 1; continue
        if pos + 2 < len(path): out.append((a, b, path[pos + 2]))
        pos += 2
    return C, out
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
        C, links = bumplinks(M)
        for a, j, c in links:
            for t in (j, c):
                e = subtree_end(C, t, len(M))
                Mn = tuple(M[:t] + M[t:e] + M[t:])
                if len(Mn) <= 60: cands.add(Mn)
    keep = []; tried = 0
    for Mn in sorted(cands, key=len):
        tried += 1
        if not list(Mn) < SROT: continue
        s = subprocess.run([BMS, '-s', ms(Mn)], capture_output=True, text=True).stdout.strip()
        if s != '1': continue
        C, links = bumplinks(list(Mn))
        if C is None: continue
        keep.append([list(c) for c in Mn])
    json.dump(keep, open(out_path, 'w'))
    print('source matrices', len(mats), 'candidates', len(cands), 'kept (standard, below SRO, C2)', len(keep))
    print('exit=0')
