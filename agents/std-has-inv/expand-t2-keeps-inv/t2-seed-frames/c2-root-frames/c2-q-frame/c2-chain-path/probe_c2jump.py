"""c2-chain-path (2026-12-11): structural scan for a jump on the path of the untopped case.  For each matrix
(x the last column, r = P_2(x), q = P_0(x) != r, q not the last counted child of r; C2 if upg(x - 1) != none, else C1),
c0 = the last counted child of r in T = M.take x; if c0 is not topped in T, the row-0 path c0 -> q - 1 is split into
links: bump (the column is bump(parent)), counted, or JUMP (neither: an upgrade target that is topped).  The C1
analogue of a JUMP is the counterexample of V3C1LinksCex.lean.  No valuation is computed.
usage: python3 probe_c2jump.py SET.(pkl|json) [procs]"""
import sys, pickle, collections
sys.path.insert(0, '/home/koteitan/proofs/trio/tools')
import ytosk_eval2 as Y2
from multiprocessing import Pool
def S(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def analyze(M):
    M = [tuple(c) for c in M]; x = len(M) - 1
    if x < 1 or M[x][2] == 0: return 'no t2', None
    e = Y2.Ev2(M)
    r = e.par(2, x); q = e.par(0, x)
    if r is None or q is None or q == r: return 'no t2', None
    def counted(i, d): return M[d] != e.bump(i) and not (d in e.upgs and e.topped(d))
    # CL of r in T = M.take x: x is the last column; children of r in T are those < x
    T = M[:x]; eT = Y2.Ev2(T)
    def countedT(i, d): return T[d] != eT.bump(i) and not (d in eT.upgs and eT.topped(d))
    clT = [d for d in eT.children[r] if countedT(r, d)]
    clM = [d for d in e.children[r] if counted(r, d)]
    if clM and clM[-1] == q: return 'q last counted', None
    kind = 'C2' if e._upg[x - 1] is not None else 'C1'
    if not clT: return kind + ' no c0', None
    c0 = clT[-1]
    if eT.topped(c0): return kind + ' topped', None
    a = q - 1; path = [a]
    while a is not None and a > c0:
        a = eT.par(0, a); path.append(a)
    if a != c0: return kind + ' q-1 not below c0', None
    path = path[::-1]
    kinds = ['bump' if T[b] == eT.bump(p) else ('counted' if countedT(p, b) else 'JUMP') for p, b in zip(path, path[1:])]
    k = kind + ' untopped ' + ('JUMP' if 'JUMP' in kinds else 'nojump')
    return k, (len(M), S(M), r, c0, q, path, kinds)
def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        k, info = analyze(M); cnt[k] += 1
        if info and (k not in ex or info[0] < ex[k][0]): ex[k] = info
    return cnt, ex
if __name__ == '__main__':
    import json
    data = json.load(open(sys.argv[1])) if sys.argv[1].endswith(".json") else pickle.load(open(sys.argv[1], "rb"))
    if isinstance(data, dict): data = data.get("mats") or data.get("matrices") or list(data.values())[0]
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 200] for i in range(0, len(data), 200)]):
            tot.update(c)
            for k, v in e.items():
                if k not in best or v[0] < best[k][0]: best[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, v)
