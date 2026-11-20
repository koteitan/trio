"""c2-chain-sides (2026-11-20): why CountSide.level (s' <= v_M(a) at a counted link a -> b of the chain) holds.
N = M[n], s' = v_N(q).  Counted: v_M(c0) vs s'; at each column a of the path from c0 down to q - 1 (q - 1 excluded):
v_M(a) vs v_M(c0), v_M(a) vs s', v_M(a) vs v_M(P_0(a)) (a != c0), whether a is topped, and s' vs v_M(q - 1);
for a != c0: where P_1(a) is (on the path above a / r / elsewhere), v_M(a) vs v_M(P_1(a)), and whether a is a bump child of
P_0(a); for c0: whether P_1(c0) = r, and v_M(c0) vs v_M(q).
Greedy parse of the path into counted links and bump links (as in ../probe_chainres.py): for each source a != c0 of a counted
link, the kind of P_1(a) (r, a counted source on the path, a bump source, a bump middle j, the end c of a bump link, other),
row 2 of a, whether upg_M(a) = c0, v_M(a) vs v_M(c0); and v_M(q) vs v_M(q - 1).
The order of the link kinds along the path (B = bump link, C = counted link): whether every bump link comes before every
counted link (the shape B...BC...C); for a path of one bump link, whether children(c0) = [c0 + 1], children(c0 + 1) = [c0 + 2]
and c0 + 2 = q - 1, in M and in N, and v(P_1(c0)) vs v(r).
usage: nice -n 15 python3 probe_level.py nmax file.json [...]"""
import sys, os, json, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..'))
sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
from probe_c2res import A, trio, mstr
from probe_inv3_prefix import lt
def cmpT(a, b): return '<' if lt(a, b) else ('=' if a == b else '>')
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
        note('pairs', None)
        note('v_M(c0) %s s\'' % cmpT(C.v(c0), sq), (n, c0))
        note('s\' %s v_M(q-1)' % cmpT(sq, C.v(k)), (n, k))
        path = []; i = k
        while i is not None and i != c0 and i > r: path.append(i); i = C.e.par(0, i)
        if i != c0 or c0 == k: continue
        path = [c0] + path[::-1]
        note('c0: P_1(c0) = r %s, v_M(c0) %s v_M(q)' % (C.e.par(1, c0) == r, cmpT(C.v(c0), C.v(q))), (n, c0))
        for a in path[1:-1]:
            p1 = C.e.par(1, a); p0 = C.e.par(0, a)
            where = 'r' if p1 == r else ('path' if p1 in path[:path.index(a)] else 'elsewhere')
            vb = C.v(p1) if p1 is not None else None
            note('path col below c0: bump child of P_0 %s, P_1 %s, v_M(a) %s v_M(P_1 a)' % (M[a] == C.e.bump(p0), where, cmpT(C.v(a), vb) if vb is not None else 'none'), (n, a))
        kind = {}; pos = 0
        while pos < len(path) - 1:
            a, b = path[pos], path[pos + 1]
            if C.CL(a) and C.CL(a)[-1] == b and CN.CL(a) and CN.CL(a)[-1] == b:
                kind.setdefault(a, 'count source'); pos += 1; continue
            kind.setdefault(a, 'bump source'); kind[b] = 'bump middle'
            if pos + 2 < len(path): kind.setdefault(path[pos + 2], 'bump end')
            pos += 2
        note('v_M(q) %s v_M(q-1)' % cmpT(C.v(q), C.v(k)), (n, q))
        seq = []; pp = 0
        while pp < len(path) - 1:
            a2, b2 = path[pp], path[pp + 1]
            if C.CL(a2) and C.CL(a2)[-1] == b2 and CN.CL(a2) and CN.CL(a2)[-1] == b2: seq.append('C'); pp += 1
            else: seq.append('B'); pp += 2
        sq_ = ''.join(seq)
        if sq_ == 'B':
            note('one bump link: children_M(c0) = [c0+1] %s, children_M(c0+1) = [c0+2] %s, c0+2 = q-1 %s, same in N %s, P_1(c0) = r %s' % (
                C.ch(c0) == [c0 + 1], C.ch(c0 + 1) == [c0 + 2], c0 + 2 == k, CN.ch(c0) == [c0 + 1] and CN.ch(c0 + 1) == [c0 + 2],
                C.e.par(1, c0) == r), (n, c0))
        note('link order: bump links before counted links %s (numbers of B and C: %d, %d)' % ('CB' not in sq_, sq_.count('B'), sq_.count('C')), (n, sq_))
        for a in path[1:-1]:
            if kind.get(a) != 'count source': continue
            p1 = C.e.par(1, a)
            pk = 'r' if p1 == r else (kind.get(p1, 'other') if p1 in path else 'other')
            note('count source a != c0: P_1(a) %s, row 2 %d, upg(a) = c0 %s, v_M(a) %s v_M(c0)' % (pk, M[a][2], C.upg(a) == c0, cmpT(C.v(a), C.v(c0))), (n, a))
        for a in path[:-1]:
            note('path col: v_M(a) %s v_M(c0), v_M(a) %s s\', topped %s' % (cmpT(C.v(a), C.v(c0)), cmpT(C.v(a), sq), C.e.topped(a)), (n, a))
            if a != c0:
                note('path col below c0: v_M(a) %s v_M(P_0 a)' % cmpT(C.v(a), C.v(C.e.par(0, a))), (n, a))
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
