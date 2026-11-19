"""Case C2 (2026-11-20): the residuals C2ChainShape and C2ChainSides of V3C2ChainAsm.lean (codex task 34), field by field.
N = M[n], s' = v_N(q), a0 = v_M(q), c0 the last counted child of r in M.  The path from c0 down to q - 1 is read as links:
  counted link a -> b : b is the last counted child of a in M and in N (CountLink)
  bump link a -> c    : the last child j of a is its bump child in M and N, and c is the last child of j in M and N (BumpLink)
Shape: c0 != q - 1 and every step of the path is one of the two links.
CountSide: vSame, level (s' <= v_M(a)), earlier, step (StepSide: trigger agreement; with a trigger, both low 0 and CutA of the
arguments, or both low nonzero and equal high parts).
BumpSide: baseSame (v of P_1(a) in M and N), grandSum (SumTail of the o's of the children of j), grandOmega (OmegaSide of their sum),
bumpSum (SumTail of 1 :: the bump terms of the children of a), bumpOmega (OmegaSide of that sum), parentAdd (Retained of
v(P_1 a) + omega(...)).
RootSide: earlier, ordered (the o_N of CL_M(r) do not increase), step (RootStepSide: as StepSide with CutAN in place of CutA).
usage: nice -n 15 python3 probe_chainres.py nmax file.json [...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
import probe_qcutl as QL
from probe_c2res import A, trio, mstr
from probe_inv3_prefix import Z, ONE, lt, le, sumN, spa, split, succ, isOT
import ytosk_eval as Y
def summ(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out
def strip_suffix(T, X):
    a, b = summ(T), summ(X)
    if len(b) > len(a) or a[len(a) - len(b):] != b: return None
    return a[:len(a) - len(b)]
def retained(s, V, X, X2):
    P1 = strip_suffix(Y.add(V, X), X); P2 = strip_suffix(Y.add(V, X2), X2)
    return P1 is not None and P1 == P2 and all(le(s, q[0]) for q in P1)
def sumtail(s, xs, xs2, X, X2):
    if not xs or not xs2 or xs[-1] != X or xs2[-1] != X2 or xs[:-1] != xs2[:-1]: return False
    l = xs[:-1]
    return all(isOT(t) for t in l) and retained(s, sumN(l), X, X2)
def omegaside(X, X2):
    if not X or not X2 or X[0] != X2[0] or X2[2] != Z or X2[1] == Z: return True
    w, b, b2 = X[0], X[1], X2[1]
    h1, l1 = split(b, (succ(w), Z, Z)); h2, l2 = split(b2, (succ(w), Z, Z))
    return (l1 == Z and l2 == Z) or (l1 != Z and l2 != Z and h1 == h2)
def stepside(s, a0, va, acc, oM, oN, memo, root):
    sb, yb, _ = oM; sb2, yb2, _ = oN
    t1 = lt(acc, yb) and lt((va, Z, Z), (sb, yb, Z)); t2 = lt(acc, yb2) and lt((va, Z, Z), (sb2, yb2, Z))
    if t1 != t2: return 'trigger differs'
    if not t1: return 'ok (no trigger)'
    h1, l1 = split(yb, (succ(sb), Z, Z)); h2, l2 = split(yb2, (succ(sb2), Z, Z))
    if l1 == Z and l2 == Z:
        cuts = QL.cutsAN(s, a0, yb, memo) if root else QL.cutsAH(s, a0, yb, memo)
        return 'ok (low 0, cut)' if any(v == yb2 for v, w in cuts) else 'FAIL (low 0, no %s)' % ('CutAN' if root else 'CutA')
    if l1 != Z and l2 != Z: return 'ok (low nonzero, same high)' if h1 == h2 else 'FAIL (low nonzero, high differs)'
    return 'FAIL (low branch differs)'
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, val, info=None):
        k = '%s: %s' % (key, val); cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    cnt['C2 matrices'] += 1
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        cnt['pairs (M, n)'] += 1
        sq = CN.v(q); a0 = C.v(q); memo = {}; k = q - 1
        clr = C.CL(r); pre = clr[:-1]
        # RootSide
        note('RootSide.earlier', all(CN.o(d) == C.o(d) for d in pre), (n,))
        oo = [CN.o(d) for d in clr]
        note('RootSide.ordered', all(not lt(oo[i], oo[i + 1]) for i in range(len(oo) - 1)), (n,))
        note('RootSide.step', stepside(sq, a0, C.v(r), spa(C.v(r), sumN([C.o(d) for d in pre])), C.o(c0), CN.o(c0), memo, True), (n,))
        # path
        path = []; i = k
        while i is not None and i != c0 and i > r: path.append(i); i = C.e.par(0, i)
        if i != c0: note('Shape', 'q - 1 not below c0', (n,)); continue
        if c0 == k: note('Shape', 'c0 = q - 1', (n,)); continue
        path = [c0] + path[::-1]
        pos = 0; ok = True
        while pos < len(path) - 1:
            a, b = path[pos], path[pos + 1]
            clM, clN = C.CL(a), CN.CL(a)
            if clM and clM[-1] == b and clN and clN[-1] == b:
                note('Shape.link', 'counted', (n, a, b))
                note('CountSide.vSame', C.v(a) == CN.v(a), (n, a, b))
                note('CountSide.level', le(sq, C.v(a)), (n, a, b))
                note('CountSide.earlier', [C.o(d) for d in clM[:-1]] == [CN.o(d) for d in clN[:-1]], (n, a, b))
                note('CountSide.step', stepside(sq, a0, C.v(a), spa(C.v(a), sumN([C.o(d) for d in clM[:-1]])), C.o(b), CN.o(b), memo, False), (n, a, b))
                pos += 1; continue
            j = b
            chM, chN = C.ch(a), CN.ch(a)
            isb = M[j] == C.e.bump(a) and chM and chM[-1] == j and chN and chN[-1] == j and N[j] == CN.e.bump(a)
            if isb and pos + 2 < len(path):
                c = path[pos + 2]
                if C.ch(j) and C.ch(j)[-1] == c and CN.ch(j) and CN.ch(j)[-1] == c:
                    note('Shape.link', 'bump', (n, a, c))
                    p1M, p1N = C.e.par(1, a), CN.e.par(1, a)
                    vbM = C.v(p1M) if p1M is not None else Z; vbN = CN.v(p1N) if p1N is not None else Z
                    note('BumpSide.baseSame', vbM == vbN, (n, a, c))
                    gM = [C.o(d) for d in C.ch(j)]; gN = [CN.o(d) for d in CN.ch(j)]
                    note('BumpSide.grandSum', sumtail(sq, gM, gN, C.o(c), CN.o(c)), (n, a, c))
                    GM, GN = sumN(gM), sumN(gN)
                    note('BumpSide.grandOmega', omegaside(GM, GN), (n, a, c))
                    btM = [ONE] + [C.bumpTerm(a, d) for d in chM]; btN = [ONE] + [CN.bumpTerm(a, d) for d in chN]
                    note('BumpSide.bumpSum', sumtail(sq, btM, btN, Y.omega(GM), Y.omega(GN)), (n, a, c))
                    note('BumpSide.bumpOmega', omegaside(sumN(btM), sumN(btN)), (n, a, c))
                    note('BumpSide.parentAdd', retained(sq, vbM, Y.omega(sumN(btM)), Y.omega(sumN(btN))), (n, a, c))
                    pos += 2; continue
            note('Shape.link', 'NEITHER', (n, a, b)); ok = False; break
        note('Shape', 'ok' if ok else 'a link of neither kind', (n,))
    return cnt, ex
def work(args):
    batch, nmax = args
    tot = collections.Counter(); exs = {}
    for M in batch:
        try: c, e = measure(M, nmax)
        except Exception as err:
            c = collections.Counter({'exception %s' % type(err).__name__: 1}); e = {'exception': (len(M), mstr(M), repr(err))}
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
    for k, v in sorted(exs.items()):
        if 'FAIL' in k or 'False' in k or 'NEITHER' in k or 'differs' in k or 'exception' in k or 'not below' in k or 'c0 = q' in k: print('EX', k, v)
    print('exit=0')
