"""probe_w: the class of RootEdgeW on M alone (upgrade steps with 0 < w, w != V; level 0).
Per step: is anything lost, the subscripts of the lost summands, whether all components of the lost summands are
<= Omega_{V'} / <= Omega_w / < W / literally components of V' / below a component of V';
and the column k (a child of a bump child of q) with v(k) = w: guarded (r <=_1 k) or not, row 1 of k against row 1 of r."""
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
    VM = C.v(r); q = C.e.par(0, x)
    if q is None or q == r: return cnt, ex
    X = sumN([ONE] + [C.bumpTerm(q, j) for j in C.ch(q) if j < x])
    V2 = Y.sf(Y.add(VM, Y.omega(X))); W = last(V2); w = W[0]
    if w == Z or w == VM: return cnt, ex
    cnt['steps in the class'] += 1
    ks = [k for j in C.ch(q) if j < x and M[j] == C.e.bump(q) for k in C.ch(j) if C.v(k) == w]
    kk = ks[0] if ks else None
    kinfo = 'no k' if kk is None else ('k guarded' if le1(C, r, kk) else 'k unguarded') + (
        ' e1(k)%se1(r)' % ('<' if M[kk][1] < M[r][1] else ('=' if M[kk][1] == M[r][1] else '>')))
    sV, sV2 = summ(VM), summ(V2)
    lost = [s for s in sV if s not in sV2]
    gs = [g for s in lost for g in comps(Z, s) if g != Z]
    if not gs:
        note('%s | w%sV | lost=%s, no nonzero component' % (kinfo, '<' if lt(w, VM) else '>', bool(lost)))
        return cnt, ex
    cV2 = comps(Z, V2)
    note('%s | w%sV | lost levels=%s | all<=Om_V2:%s all<=Om_w:%s all<W:%s allLit:%s all<=comp:%s' % (
        kinfo, '<' if lt(w, VM) else '>', sorted({'0' if s[0] == Z else ('w' if s[0] == w else '<w') for s in lost}),
        all(le(g, (V2, Z, Z)) for g in gs), all(le(g, (w, Z, Z)) for g in gs), all(lt(g, W) for g in gs),
        all(g in cV2 for g in gs), all(any(le(g, d) for d in cV2) for g in gs)),
        ('r', r, 'q', q, 'k', kk, 'V', T(VM), 'W', T(W), 'lost', [T(s) for s in lost]))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
