"""show_w: steps of the class 0 < w < V (upgrade case): V, W, the lost summands, and the levels of the copy frames
(n = 2) with the column i they belong to.  Two kinds are printed: steps that lose a summand, and steps with a
frame level u < w."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'v-dom'))
from common import *
def show(matrix, lim):
    c = t2ctx(matrix)
    if c is None: return
    M, x, r, L, C = c
    q = C.e.par(0, x)
    if q is None or q == r: return
    VM = C.v(r)
    X = sumN([ONE] + [C.bumpTerm(q, j) for j in C.ch(q) if j < x])
    V2 = Y.sf(Y.add(VM, Y.omega(X))); W = last(V2); w = W[0]
    if w == Z or w == VM: return
    lost = [s for s in summ(VM) if s not in summ(V2)]
    lv = {}
    for CN, CP, V, V2n, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, 2):
        for u in us: lv.setdefault(u, set()).add(i)
    low = [u for u in lv if lt(u, w)]
    kind = 'LOST' if lost else ('LOWLEVEL' if low else None)
    if kind is None or lim[kind] >= 6: return
    lim[kind] += 1
    ks = [k for j in C.ch(q) if j < x and M[j] == C.e.bump(q) for k in C.ch(j) if C.v(k) == w]
    print(kind, mstr(M), '\n   r', r, M[r], 'q', q, M[q], 'x', x, M[x], 'k', ks, [M[k] for k in ks],
          '\n   V', T(VM), '| W', T(W), '| lost', [T(s) for s in lost],
          '\n   levels', [(T(u), sorted(lv[u]), 'u<w' if lt(u, w) else ('u=w' if u == w else 'u>w')) for u in lv])
if __name__ == '__main__':
    lim = collections.Counter()
    for f in SETS:
        if f.split('/')[-1].replace('.pkl', '') in sys.argv[1:]:
            data = load(f); random.seed(11)
            if len(data) > 4000: data = random.sample(list(data), 4000)
            for m in data:
                show(m, lim)
                if lim['LOST'] >= 6 and lim['LOWLEVEL'] >= 6: raise SystemExit
