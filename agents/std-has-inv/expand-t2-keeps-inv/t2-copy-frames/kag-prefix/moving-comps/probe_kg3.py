"""probe_kg3: the moving components of s - a at the copy frames (a <= s, V < s), by their position.
s - a = psi_w(Y) + c'.  A moving component g (under subscripts > V only, at the level u) is, when w > V and w >= u:
  Y itself ('arg'), a moving component of Y ('in arg'), a moving component of w - V ('in sub'), or of c' ('tail').
Per g: the position, w against a (w = a, w < a, w > a), and the first alternative that holds:
  literally a moving component of a - V ('lit'), <= Omega_s ('Om_s'), <= the state B ('B'),
  <= a moving component of a - V ('alt3'), none ('FAIL')."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'v-dom'))
from common import *
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    for n in (2, 3):
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            s, y, tl = CP.o(cc)
            if tl != Z or not lt(V, s): continue
            if not le(a, s): cnt['frames with s < a'] += len(us); continue
            D = Y.sub(s, a)
            if not D: continue
            w, Yw, ct = D
            wa = 'w=a' if w == a else ('w<a' if lt(w, a) else 'w>a')
            for u in us:
                dA = compsA(V, u, Y.sub(a, V))
                if lt(w, u) or not lt(V, w): parts = []
                else: parts = [('arg', [Yw]), ('in arg', compsA(V, u, Yw)), ('in sub', compsA(V, u, Y.sub(w, V)))]
                parts.append(('tail', compsA(V, u, ct)))
                for name, gs in parts:
                    for g in set(gs):
                        k = 'lit' if g in dA else ('Om_s' if le(g, (s, Z, Z)) else ('B' if le(g, B) else ('alt3' if any(le(g, d) for d in dA) else 'FAIL')))
                        note('%s %s: %s' % (wa, name, k), (n, i, cc, 'u', T(u), 'V', T(V), 'a', T(a), 's-a', T(D), 'g', T(g)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
