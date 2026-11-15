"""qn: search for a 'corner' (a component B + g' of s' at a path level of r) by a t = 1 expansion whose bad root lies
above r (2026-11-15, agent QN).

Base A below SRO with last column z, e2(z) = 0, e1(z) >= 1, bad root m = P_1(z), and columns r, q, j with
  j = bump(q) a child of q, z a descendant of j (inside the subtree of j), r = P_0(q), m < r (m an ancestor of r),
  r with a child before q.
N = A[n] (n = 2, 3) contains, inside the subtree of j, an ascended copy of [m, ..., r, children of r, q, j, ...].
Candidates: M = N[:k] ++ [bump(q)] for every k from len(A) - 1 to len(N).  Each M below SRO that is standard
(yaBMS bms -s) is measured with qn6.measure (the targets and the residuals).
usage: CAP=300 python3 graft3.py SETNAME..."""
import sys, os, json, collections, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qn6 import *
import trio
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
def std(M):
    r_ = subprocess.run([BMS, '-s', mstr(M)], capture_output=True, text=True)
    return r_.stdout.strip() == '1'
def bases_of(M):
    """the triples (r, q, j) of a base A = M"""
    z_ = len(M) - 1
    if z_ < 4 or M[z_][2] != 0 or M[z_][1] == 0 or not M < SRO or len(M) > 26: return []
    m = par(M, 1, z_)
    if m is None: return []
    out = []
    c = par(M, 0, z_)
    while c is not None and c > m:
        j = c; q = par(M, 0, j)
        if q is not None and q > m and M[q][2] == 1 and M[j] == (M[q][0] + 1, M[q][1], 1):
            r = par(M, 0, q)
            if r is not None and r > m and any(par(M, 0, d) == r for d in range(r + 1, q)):
                out.append((r, q, j))
        c = par(M, 0, c)
    return out
if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '300'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1][:-4] in names]
    tot = collections.Counter(); exs = {}; seen = set(); seenb = set()
    for f in sets:
        bases = []
        for m_ in load(f):
            M = [tuple(c) for c in m_]
            key = mstr(M)
            if key in seenb: continue
            b = bases_of(M)
            if not b: continue
            seenb.add(key); bases.append((M, b))
        bases.sort(key=lambda t: len(t[0]))
        tot['bases'] += len(bases[:CAP])
        for A, trip in bases[:CAP]:
            for n in (2, 3):
                N = [tuple(c) for c in trio.expand([list(c) for c in A], n)]
                for (r, q, j) in trip:
                    x = (A[q][0] + 1, A[q][1], 1)
                    for k in range(len(A) - 1, len(N) + 1):
                        M1 = N[:k] + [x]
                        key = mstr(M1)
                        if key in seen: continue
                        seen.add(key)
                        if not M1 < SRO: tot['not below SRO'] += 1; continue
                        if not std(M1): tot['not standard'] += 1; continue
                        tot['standard'] += 1
                        c, e_ = measure(M1)
                        if not c: tot['standard, not qn'] += 1
                        for k_, v in c.items(): tot[k_] += v
                        for k_, v in e_.items():
                            if k_ not in exs or v[0] < exs[k_][0]: exs[k_] = v
        print(f.split('/')[-1], json.dumps(dict(tot)), flush=True)
    print('FINAL')
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
