"""c2-chain-path (2026-11-20): the value fields of a bump link a -> j -> c (BumpSideR2 of V3C2BumpList.lean).  N = M[n], s' = v_N(q).
grandRet: V = the sum of o over the children of j before c, X = o_M(c), X' = o_N(c).
bumpRet:  V = 1 + the bump terms of the children of a before j, X = omega(G), X' = omega(G'), G (G') the sum of o over the children
          of j in M (N).
parentAdd: V = v(P_1(a)), X = omega(1 + all bump terms of the children of a) in M, X' the same in N.
Counted for each: whether the earlier list is empty (V = 0 or 1), whether every summand of V is >= X and >= X' (then add is a
concatenation), the least subscript of the summands of V against s', and whether Retained holds.
usage: nice -n 15 python3 probe_bumpret.py nmax file.json [...]"""
import sys, os, json, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..'))
sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
from probe_c2res import A, trio, mstr
from probe_inv3_prefix import Z, ONE, lt, le, sumN
import ytosk_eval as Y
import probe_chainres as CR
def summ(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out
def cmpT(a, b): return '<' if lt(a, b) else ('=' if a == b else '>')
def facts(tag, V, X, X2, sq, note, info):
    sV = summ(V)
    cat = all(not lt(t, X) and not lt(t, X2) for t in sV)
    least = min((t[0] for t in sV), key=lambda w: 0, default=None)
    lows = [t for t in sV if lt(t[0], sq)]
    note('%s: V empty %s, every summand of V >= X and X\' %s, a summand of V with subscript < s\' %s, Retained %s' % (
        tag, V == Z, cat, bool(lows), CR.retained(sq, V, X, X2)), info)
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
        path = []; i = k
        while i is not None and i != c0 and i > r: path.append(i); i = C.e.par(0, i)
        if i != c0 or c0 == k: continue
        path = [c0] + path[::-1]; pos = 0
        while pos < len(path) - 1:
            a, b = path[pos], path[pos + 1]
            if C.CL(a) and C.CL(a)[-1] == b and CN.CL(a) and CN.CL(a)[-1] == b: pos += 1; continue
            j = b; c = path[pos + 2]; pos += 2
            chj = C.ch(j); cha = C.ch(a)
            note('bump link: children of j %d, children of a %d' % (len(chj), len(cha)), (n, a, j, c))
            GM = sumN([C.o(d) for d in chj]); GN = sumN([CN.o(d) for d in CN.ch(j)])
            facts('grandRet', sumN([C.o(d) for d in chj[:-1]]), C.o(c), CN.o(c), sq, note, (n, a, j, c))
            facts('bumpRet', sumN([ONE] + [C.bumpTerm(a, d) for d in cha[:-1]]), Y.omega(GM), Y.omega(GN), sq, note, (n, a, j, c))
            p1 = C.e.par(1, a)
            vb = C.v(p1) if p1 is not None else Z
            BM = sumN([ONE] + [C.bumpTerm(a, d) for d in cha]); BN = sumN([ONE] + [CN.bumpTerm(a, d) for d in CN.ch(a)])
            facts('parentAdd', vb, Y.omega(BM), Y.omega(BN), sq, note, (n, a, j, c))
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
            kk = tuple(map(tuple, m))
            if kk not in seen: seen.add(kk); mats.append(kk)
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
