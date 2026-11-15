"""Case C2: the frames inside the subtree of c0 (the last counted child of r in M), M against N = M[n].
For every column i with c0 <= i < q in the subtree of c0 whose o changes:
  shape: v_N(i) = v_M(i)?  CL_N(i) = CL_M(i) = Lc ++ [c] with o_N = o_M on Lc?  (the cases of FrameShape)
  for the frame of the last counted child c at i (state B_i, o_M(c) = psi_s(y), o_N(c) = psi_s'(y')):
    does it rewrite in M / in N;  are the high parts of y', y at Omega_{s+1} equal;  are both low parts 0;
  NoCross(i): (rewrites in M and high parts differ)  ->  (both low parts are 0 and it rewrites in N);
  ArgRel(i): LhdE (argument of o_N(i)) (argument of o_M(i)).
The same for the frame of c0 at r.  The lines "C2NoCross" are the two fields of the Lean definition (V3AC2Root.lean),
at all columns of the subtree of c0.  usage: nice -n 15 python3 probe_nocross.py nmax file.json [...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import probe_c2res as PR
from probe_c2res import A, trio, Y, Z, ONE, lt, le, lhd, lhdE, summ, mstr, spa, sumN, split, succ, H
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s.%s' % (key, ok)] += 1
        if ok is False and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    cnt['C2 matrices'] += 1
    def frame(CN, i, cl, tag, n):
        a = C.v(i); c = cl[-1]
        B = spa(a, sumN([C.o(d) for d in cl[:-1]]))
        s, y, _ = C.o(c); s2, y2, _ = CN.o(c)
        tM = lt(B, y) and lt((a, Z, Z), (s, y, Z)); tN = lt(B, y2) and lt((a, Z, Z), (s2, y2, Z))
        hM, lM = split(y, (succ(s), Z, Z)); hN, lN = split(y2, (succ(s), Z, Z))
        if not tM: cls = 'no rewriting in M'
        elif hN == hM: cls = 'rewriting in M, same high part'
        else: cls = 'rewriting in M, high parts differ'
        cnt['%s frame: %s' % (tag, cls)] += 1
        if tM and hN != hM:
            note('%s frame: NoCross' % tag, lM == Z and lN == Z and tN, (n, i, c))
        if tM != tN: cnt['%s frame: rewriting differs: M %s N %s' % (tag, tM, tN)] += 1
    def frameshape(CN, i):
        # FrameShape M N rho sigma i (V3ExpT2BX.lean), the three cases
        clM, clN = C.CL(i), CN.CL(i)
        sv = CN.v(i) == C.v(i)
        if sv and clN == clM and all(CN.o(d) == C.o(d) for d in clM): return 1
        if sv and clM and clN == clM and all(CN.o(d) == C.o(d) for d in clM[:-1]):
            c = clM[-1]
            if lhd(CN.o(c), C.o(c)) and PR.isOT(CN.o(c)):
                if CN.v(c) == C.v(c) or (CN.o(c) == (CN.v(c), Z, Z) and C.o(c) == (C.v(c), Z, Z) and lhd(CN.v(c), C.v(c))):
                    return 2
        if clN == [] and clM == []: return 3
        return 0
    def nocross(CN, i, tag, n):
        # the second field of C2NoCross at the column i (the frame of its last counted child)
        cl = C.CL(i)
        if not cl: return
        a = C.v(i); c = cl[-1]
        B = spa(a, sumN([C.o(d) for d in cl[:-1]]))
        s, y, _ = C.o(c); s2, y2, _ = CN.o(c)
        tM = lt(B, y) and lt((a, Z, Z), (s, y, Z)); tN = lt(B, y2) and lt((a, Z, Z), (s2, y2, Z))
        hM, lM = split(y, (succ(s), Z, Z)); hN, lN = split(y2, (succ(s), Z, Z))
        if tM and hN != hM:
            note('C2NoCross, field 2 (%s)' % tag, lM == Z and lN == Z and tN, (n, i, c))
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        cnt['pairs (M, n)'] += 1
        frame(CN, r, Lc0 + [c0], 'r', n)
        nocross(CN, r, 'the frame of c0 at r', n)
        for i in range(c0, len(M)):
            j = i
            while j is not None and j > c0: j = C.e.par(0, j)
            if j != c0: continue
            k = frameshape(CN, i)
            note('C2NoCross, field 1: FrameShape at a column of subT(c0)', k != 0, (n, i))
            cnt['FrameShape case %d' % k] += 1
            nocross(CN, i, 'a column of subT(c0)', n)
        for i in range(c0, q):
            j = i
            while j is not None and j > c0: j = C.e.par(0, j)
            if j != c0: continue
            if CN.o(i) == C.o(i): continue
            cnt['columns of subT(c0) with a changed o'] += 1
            if CN.v(i) != C.v(i):
                note('changed v: CL_M(i) = CL_N(i) = []', C.CL(i) == [] and CN.CL(i) == [], (n, i))
                continue
            clM, clN = C.CL(i), CN.CL(i)
            ok2 = clM == clN and bool(clM) and all(CN.o(d) == C.o(d) for d in clM[:-1]) and lhd(CN.o(clM[-1]), C.o(clM[-1]))
            note('same v: the last counted child goes down by Lhd z, the others are equal', ok2, (n, i))
            if not ok2: continue
            frame(CN, i, clM, 'inner', n)
            note('same v: ArgRel(i)', lhdE(CN.o(i)[1], C.o(i)[1]), (n, i))
    return cnt, ex
def work(args):
    batch, nmax = args
    tot = collections.Counter(); exs = {}
    for M in batch:
        try: c, e = measure(M, nmax)
        except Exception as err:
            c = collections.Counter({'exception': 1}); e = {'exception': (len(M), mstr(M), repr(err))}
        tot.update(c)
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
    batches = [(mats[i:i + 10], nmax) for i in range(0, len(mats), 10)]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for c, e in pool.imap_unordered(work, batches):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('files', [f.split('/')[-1] for f in sys.argv[2:]], 'distinct matrices', len(mats), 'nmax', nmax)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
