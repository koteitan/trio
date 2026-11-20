"""c2-chain-sides (2026-11-20): the fields of ChainSide.counted at EVERY counted link a -> b with Anc0 M c0 a and Anc0 M b (q - 1)
(the Lean quantifier), not only at the links met when the path is parsed into counted and bump links.  N = M[n], s' = v_N(q).
A counted link a -> b: b is the last counted child of a in M and in N.  Counted: whether a is the middle column j of a bump
link (the bump child and last child of its parent), level (s' <= v_M(a)), earlier (the earlier counted children keep o).
usage: nice -n 15 python3 probe_allcount.py nmax file.json [...]"""
import sys, os, json, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..'))
sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
from probe_c2res import A, trio, mstr
from probe_inv3_prefix import le
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(k, info):
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        sq = CN.v(q); k = q - 1
        anc = []; i = k
        while i is not None and i >= c0: anc.append(i); i = C.e.par(0, i)
        if c0 not in anc: continue
        for a in anc:
            clM, clN = C.CL(a), CN.CL(a)
            if not (clM and clN and clM[-1] == clN[-1] and clM[-1] in anc): continue
            p0 = C.e.par(0, a)
            mid = p0 is not None and a != c0 and M[a] == C.e.bump(p0) and C.ch(p0)[-1] == a
            note('counted link a -> b: a a bump middle column %s, level %s, earlier %s' % (
                mid, le(sq, C.v(a)), [C.o(d) for d in clM[:-1]] == [CN.o(d) for d in clN[:-1]]), (n, a, clM[-1]))
    return cnt, ex
def work(args):
    batch, nmax = args; tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M, nmax); tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    return tot, exs
if __name__ == '__main__':
    from multiprocessing import Pool
    nmax = int(sys.argv[1]); mats = []; seen = set()
    for f in sys.argv[2:]:
        for m in json.load(open(f)):
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            k = tuple(map(tuple, m))
            if k not in seen: seen.add(k); mats.append(k)
    tot = collections.Counter(); exs = {}
    with Pool(int(os.environ.get('NP', '6'))) as pool:
        for c, e in pool.imap_unordered(work, [(mats[i:i + 10], nmax) for i in range(0, len(mats), 10)]):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('distinct matrices', len(mats), 'nmax', nmax)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
    print('exit=0')
