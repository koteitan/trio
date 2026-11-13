"""HDiagStep, bump edge (2026-11-14): in DiagCase matrices (t = 1 last column, tA has a diagonal point), edges (c, d) on the
row-0 path to x with d a bump child of c: does o(d) have a diagonal 'here' node at its top (arg B != 0, cof B big mu, mu >= v(d))?
If so, does o(c) have a DiagAt with the same B, mu?"""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, sumN, cof
from pv2 import load
from rightpath import walk
def diag_nodes(t):
    """here-nodes on the rightmost path: (a, b, mu) with b != 0, cof b = big mu, not mu < a"""
    out = []
    path, _ = walk(t)
    for nd in path:
        a, b, _ = nd
        if b == Z: continue
        cf = cof(b)
        if isinstance(cf, tuple) and cf[0] == 'big' and not lt(cf[1], a):
            out.append((a, b, cf[1]))
    return out
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter()
    if not M < SRO: return cnt
    x = len(M) - 1
    if x < 1 or M[x] == (0, 0, 0) or M[x][2] != 0 or M[x][1] == 0: return cnt
    C = Ctx(M)
    if not C.ok: return cnt
    path = []; i = x
    while i is not None: path.append(i); i = C.e.par(0, i)
    path = path[::-1]
    for c, d in zip(path, path[1:]):
        if M[d] != C.e.bump(c): continue
        od = C.o(d)
        nodes_d = diag_nodes(od)
        top = [n for n in nodes_d if n[0] == od[0] and n[1] == od[1]]
        cnt['bump edges'] += 1
        cnt['top here at o(d)=%s' % bool(top)] += 1
        V = C.v(C.e.par(1, x)) if C.e.par(1, x) is not None else Z
        cnt['v(d) vs V=v(P1 x): %s' % ('V<v(d)' if lt(V, C.v(d)) else ('eq' if V == C.v(d) else 'V>v(d)'))] += 1
        ad = od[1]
        cnt['arg(d)=0:%s' % (ad == Z)] += 1
        if top:
            Bd, mu = top[0][1], top[0][2]
            nodes_c = diag_nodes(C.o(c))
            cnt['o(c) has same (B, mu)=%s' % any(n[1] == Bd and n[2] == mu for n in nodes_c)] += 1
    return cnt
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter()
    with Pool(3) as pool:
        for f in sets:
            for c in pool.imap_unordered(measure, load(f), chunksize=200): tot.update(c)
    for k, v in sorted(tot.items()): print(v, k)
