"""c2-chain-path (2026-12-11): in the untopped case C2, compare the subtree of q (columns q .. x) with the subtree of c0
(c0 .. q - 1), which S1 orders (subT(q) <= subT(c0)): equal first columns, the first offset t where they differ, the
position of x - 1 against q + t, the differing columns for t <= 2, and where the upgrade target k of x - 1 lies.
usage: python3 probe_c2shape.py SET.json ..."""
import sys, json, collections
sys.path.insert(0, '/home/koteitan/proofs/trio/tools')
import ytosk_eval2 as Y2
cnt = collections.Counter(); ex = {}
def S(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
for f in sys.argv[1:]:
    for M in json.load(open(f)):
        M = [tuple(c) for c in M]; x = len(M) - 1
        e = Y2.Ev2(M); r = e.par(2, x); q = e.par(0, x)
        T = M[:x]; eT = Y2.Ev2(T)
        def countedT(i, d): return T[d] != eT.bump(i) and not (d in eT.upgs and eT.topped(d))
        clT = [d for d in eT.children[r] if countedT(r, d)]
        c0 = clT[-1]
        if eT.topped(c0): continue
        k = e._upg[x - 1]
        sq = M[q:]; sc = M[c0:q]
        t = next((i for i in range(min(len(sq), len(sc))) if sq[i] != sc[i]), None)
        key = ('colq==colc0 %s' % (M[q] == M[c0]),
               'first diff t=%s' % t, 'x-1 vs q+t: %s' % (None if t is None else ('=' if x-1==q+t else ('>' if x-1>q+t else '<'))),
               'diff col: q %s c0 %s' % ((M[q+t] if t is not None else None), (M[c0+t] if t is not None else None)) if t is not None and t <= 2 else '',
               'k: %s' % ('anc of r' if k < r else ('r' if k == r else ('x' if k == x else 'other'))),
               )
        cnt[key] += 1
        if key not in ex or len(M) < len(ex[key]): ex[key] = M
for kk, v in sorted(cnt.items()): print(v, kk, S(ex[kk]))
