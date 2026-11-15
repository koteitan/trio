"""qn: build standard matrices with a 'corner' (a component B + g' of s') by grafting (2026-11-15, agent QN).

Base: a standard matrix M0 = P ++ [x] below SRO, x = (a+1, b, 1) with r = P_2(x), q = P_0(x) != r.
Grafts: M1 = P ++ I ++ [x] with I one of
  v1: [j] ++ asc(M0[r:q])                 j = the column of x; asc = row 0 raised by e0(j) + 1 - e0(r)
  v2: v1 ++ [(e0(r') + 1, 0, 0)]          a leaf under the copy r' of r
  v3: [j] ++ asc(M0[r:x])                 the copy includes q and its children
  v4: v3 ++ [(e0(r') + 1, 0, 0)]
  v5: [j] ++ asc(M0[r:q]) ++ asc(q)       the copy of q as a leaf
Each M1 below SRO that is standard (yaBMS bms -s) is measured with qn5.measure (the targets and the residuals).
usage: CAP=2000 python3 graft_corner.py SETNAME...   (bases: the qn or C configurations of the sets, the shortest first)"""
import sys, os, json, collections, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qn5 import *
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
def std(M):
    r_ = subprocess.run([BMS, '-s', mstr(M)], capture_output=True, text=True)
    return r_.stdout.strip() == '1'
def grafts(M0):
    x = len(M0) - 1; P = M0[:x]; X = M0[x]
    r = par(M0, 2, x); q = par(M0, 0, x)
    j = X
    d = j[0] + 1 - M0[r][0]
    asc = lambda cols: [(c[0] + d, c[1], c[2]) for c in cols]
    leaf = (M0[r][0] + d + 1, 0, 0)
    out = {}
    out['v1'] = P + [j] + asc(M0[r:q]) + [X]
    out['v2'] = P + [j] + asc(M0[r:q]) + [leaf] + [X]
    out['v3'] = P + [j] + asc(M0[r:x]) + [X]
    out['v4'] = P + [j] + asc(M0[r:x]) + [leaf] + [X]
    out['v5'] = P + [j] + asc(M0[r:q]) + asc([M0[q]]) + [X]
    return out
if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '2000'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1][:-4] in names]
    tot = collections.Counter(); exs = {}
    seen = set()
    for f in sets:
        bases = []
        for m in load(f):
            M = [tuple(c) for c in m]; x = len(M) - 1
            if x < 2 or M[x][2] == 0 or not M < SRO or len(M) > 40: continue
            r = par(M, 2, x); q = par(M, 0, x)
            if r is None or q is None or q == r: continue
            # a counted child of r before q is needed for B != 0: r has a child before q
            if not any(par(M, 0, c) == r for c in range(r + 1, q)): continue
            bases.append(M)
        bases.sort(key=len)
        tot['bases'] += len(bases[:CAP])
        for M0 in bases[:CAP]:
            for name, M1 in grafts(M0).items():
                key = mstr(M1)
                if key in seen: continue
                seen.add(key)
                if not M1 < SRO: tot[name + ' not below SRO'] += 1; continue
                if not std(M1): tot[name + ' not standard'] += 1; continue
                tot[name + ' standard'] += 1
                c, e = measure(M1)
                for k, v in c.items(): tot[name + ' ' + k] += v
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
        print(f.split('/')[-1], json.dumps(dict(tot)), flush=True)
    print('FINAL')
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
