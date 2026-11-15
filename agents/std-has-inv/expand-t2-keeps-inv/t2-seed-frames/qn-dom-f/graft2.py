"""qn: search for a 'corner' (a component B + g' of s' at a path level) by expansion (2026-11-15, agent QN).

A copy of r with its children under a bump child of q arises from a t = 1 expansion with bad root r:
base A = [..., r, ..., q, ..., j, z] below SRO with z the last column, e2(z) = 0, e1(z) = e1(q), P_0(z) = j,
j = bump(q) a child of q, P_0(q) = r = P_1(z), r with a child before q.
Then N = A[n] (n = 2, 3) = [..., r, ..., q, ..., j] ++ copies, and the candidates are M = N[:k] ++ [bump(q)] for the
cut points k at the ends of the copies and just before them.  Each M below SRO that is standard (yaBMS bms -s) is
measured with qn5.measure (the targets and the residuals).
usage: CAP=2000 python3 graft2.py SETNAME..."""
import sys, os, json, collections, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qn5 import *
import trio
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
def std(M):
    r_ = subprocess.run([BMS, '-s', mstr(M)], capture_output=True, text=True)
    return r_.stdout.strip() == '1'
def base_ok(M):
    z_ = len(M) - 1
    if z_ < 3 or M[z_][2] != 0 or M[z_][1] == 0 or not M < SRO or len(M) > 30: return None
    j = par(M, 0, z_)
    if j is None: return None
    q = par(M, 0, j)
    if q is None or M[q][2] != 1 or M[j] != (M[q][0] + 1, M[q][1], 1) or M[z_][1] != M[q][1]: return None
    r = par(M, 0, q)
    if r is None or par(M, 1, z_) != r: return None
    if not any(par(M, 0, c) == r for c in range(r + 1, q)): return None
    return r, q, j
if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '2000'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1][:-4] in names]
    tot = collections.Counter(); exs = {}; seen = set(); seenb = set()
    for f in sets:
        bases = []
        for m in load(f):
            M = [tuple(c) for c in m]
            if mstr(M) in seenb: continue
            b = base_ok(M)
            if b is None: continue
            seenb.add(mstr(M)); bases.append((M, b))
        bases.sort(key=lambda t: len(t[0]))
        tot['bases'] += len(bases[:CAP])
        for A, (r, q, j) in bases[:CAP]:
            x = (A[q][0] + 1, A[q][1], 1)
            Lb = len(A) - 1 - r
            for n in (2, 3):
                N = [tuple(c) for c in trio.expand([list(c) for c in A], n)]
                ks = set()
                for i in range(1, n):
                    e = len(A) - 1 + i * Lb
                    ks.update([e, e - 1, e - 2])
                for k in sorted(ks):
                    if k <= len(A) - 1 or k > len(N): continue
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
