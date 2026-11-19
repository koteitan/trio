"""Case C2 (2026-11-20): the side conditions of the local cut lemmas of V3C2Chain.lean (codex task 33), measured at the
counted links of the chain of changed calls.  N = M[n], s' = v_N(q), a0 = v_M(q).  For every column i with r < i < q
whose o changes between M and N and which is a counted child of p = P_0(i):
  last      : i is the last counted child of p (in M and in N)
  acc       : the counted children of p before i have the same o in M and N (so the state before i is the same)
  vp        : v(p) is the same in M and N
  trig      : the trigger decision at the step of p for i, in M and in N
  low       : if both trigger: whether the low part of the argument y of o(i) at Omega_{s+1} is 0, in M and in N
  high      : if both trigger with nonzero low parts: whether the high parts agree
  ycut      : if both trigger with zero low parts: whether y_N is a CutA s' a0 of y_M
The same fields at the step of r for c0 over CL_M(r) (the state X_M, X' of C2QCutB; c0 is the last of CL_M(r)): prefix 'r-step'.
For every changed column i that is the last child of a bump child p of g (read through the bump term of p in v(g)):
  bump: G = the sum of o over the children of p, in M and N; whether G_N is a CutA of G_M; where the head of G changes
        (sub / arg / rest); at 'arg' the low part of the head argument at Omega_{w+1} in M and N and the high parts;
        whether omega(G_N) is a CutA of omega(G_M)
usage: nice -n 15 python3 probe_chainside.py nmax file.json [...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
import probe_qcutl as QL
from probe_c2res import A, trio, mstr
from probe_inv3_prefix import Z, lt, sumN, spa, split, succ
import ytosk_eval as Y
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s: %s' % (key, ok)] += 1
        if (key not in ex or len(M) < ex[key][0]): ex['%s: %s' % (key, ok)] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    cnt['C2 matrices'] += 1
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        cnt['pairs (M, n)'] += 1
        sq = CN.v(q); a0 = C.v(q); memo = {}
        def stepside(tag, vp, vpN, accM, accN, oM, oN, info):
            sM, yM, _ = oM; sN, yN, _ = oN
            tM = lt(accM, yM) and lt((vp, Z, Z), (sM, yM, Z))
            tN = lt(accN, yN) and lt((vpN, Z, Z), (sN, yN, Z))
            cnt['%strig: M %s, N %s' % (tag, tM, tN)] += 1
            if tM != tN or not tM: return
            hM, lM = split(yM, (succ(sM), Z, Z)); hN, lN = split(yN, (succ(sN), Z, Z))
            cnt['%slow (both trigger): M %s, N %s' % (tag, '0' if lM == Z else 'nonzero', '0' if lN == Z else 'nonzero')] += 1
            if lM != Z and lN != Z: note(tag + 'high: both low nonzero, the high parts agree', hM == hN, info)
            if lM == Z and lN == Z:
                note(tag + 'ycut: both low 0, y_N is a CutA s\' a0 of y_M', any(v == yN for v, w in QL.cutsAH(sq, a0, yM, memo)), info)
        Lc0r = C.CL(r)[:-1]
        if all(CN.o(d) == C.o(d) for d in Lc0r) and CN.o(c0) != C.o(c0):
            accr = spa(C.v(r), sumN([C.o(d) for d in Lc0r]))
            stepside('r-step: ', C.v(r), CN.v(r), accr, accr, C.o(c0), CN.o(c0), (n, r, c0))
        else:
            cnt['r-step: earlier children of r changed or o(c0) unchanged'] += 1
        for i in range(r + 1, q):
            if CN.o(i) == C.o(i): continue
            p = C.e.par(0, i)
            g = C.e.par(0, p) if p is not None else None
            if g is not None and M[p] == (M[g][0] + 1, M[g][1], 1) and C.ch(p) and C.ch(p)[-1] == i:
                GM = sumN([C.o(k) for k in C.ch(p)]); GN = sumN([CN.o(k) for k in CN.ch(p)])
                note('bump: G_N is a CutA of G_M', any(v == GN for v, w in QL.cutsAH(sq, a0, GM, memo)), (n, g, p, i))
                if GM and GN:
                    (w, b, c), (w2, b2, c2) = GM, GN
                    where = 'sub' if w != w2 else ('arg' if b != b2 else ('rest' if c != c2 else 'same'))
                    cnt['bump: the head of G changes at %s' % where] += 1
                    if where == 'arg':
                        hM, lM = split(b, (succ(w), Z, Z)); hN, lN = split(b2, (succ(w), Z, Z))
                        cnt['bump arg: low M %s, N %s' % ('0' if lM == Z else 'nonzero', '0' if lN == Z else 'nonzero')] += 1
                        if lM != Z and lN != Z: note('bump arg: both low nonzero, the high parts agree', hM == hN, (n, g, p, i))
                note('bump: omega(G_N) is a CutA of omega(G_M)', any(v == Y.omega(GN) for v, w in QL.cutsAH(sq, a0, Y.omega(GM), memo)), (n, g, p, i))
            if p is None or i not in C.CL(p): continue
            clM, clN = C.CL(p), CN.CL(p)
            k = 'counted link p -> i with o(i) changed'
            cnt[k] += 1
            last = bool(clM) and clM[-1] == i and bool(clN) and clN[-1] == i
            note('last: i is the last counted child of p in M and N', last, (n, p, i))
            if not last: continue
            pre = clM[:-1]
            accsame = clN[:-1] == pre and all(CN.o(d) == C.o(d) for d in pre)
            note('acc: the earlier counted children of p keep their o', accsame, (n, p, i))
            note('vp: v(p) is the same in M and N', CN.v(p) == C.v(p), (n, p, i))
            vp = C.v(p)
            accM = spa(vp, sumN([C.o(d) for d in pre])); accN = spa(CN.v(p), sumN([CN.o(d) for d in clN[:-1]]))
            stepside('', vp, CN.v(p), accM, accN, C.o(i), CN.o(i), (n, p, i))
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
    with Pool(int(os.environ.get('NP', '6'))) as pool:
        for c, e in pool.imap_unordered(work, batches):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('files', [f.split('/')[-1] for f in sys.argv[2:]], 'distinct matrices', len(mats), 'nmax', nmax)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
    print('exit=0')
