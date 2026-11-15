"""probe_trig: what is left of the residuals at the frames that the consumer reads.
qVRAshK_KVRA3 reads VDomU and KAG2 at a copy frame (i, c) only after: cv = psi_s(y), V < s, the trigger
B < y and Omega_a < psi_s(y), and a nonzero high part of y (split y Omega_{s+1}).
Per (frame, level) with these premises ('read') and without ('unread'):
  AbsBase instances (VDomUR), those with a nonzero component;
  KAEdge: lost summands with a nonzero component (per (frame, level), not deduplicated);
  KG3: moving components of s - a (a <= s) that are not moving components of a - V, and how they are dominated."""
from common import *
from measure_res import descend
from probe_inv3_prefix import split, succ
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
            read = (tl == Z and lt(V, s) and lt(B, y) and lt((a, Z, Z), (s, y, Z))
                    and split(y, (succ(s), Z, Z))[0] != Z)
            tag = 'read' if read else 'unread'
            ast = descend(V, a); A = Y.sub(ast, V)
            sV = summ(V); sV2 = summ(V2)
            lostV = [q for q in sV if q not in sV2]
            for u in us:
                cnt['%s: frame*level' % tag] += 1
                if A and lt(u, A[0]):
                    h = (A[0], A[1], Z)
                    for q in sV2:
                        if not lt(q, h) or (h[0] == V and q in sV): continue
                        cnt['%s: AbsBase' % tag] += 1
                        if any(g != Z for g in comps(u, q)): note('%s: AbsBase with a nonzero component' % tag)
                if any(g != Z for q in lostV for g in comps(u, q)):
                    cnt['%s: KAEdge lost nonzero component' % tag] += 1
                if tl == Z and lt(V, s) and le(a, s):
                    dA = set(compsA(V, u, Y.sub(a, V)))
                    for g in set(compsA(V, u, Y.sub(s, a))):
                        if g in dA: continue
                        k = 'Om_s' if le(g, (s, Z, Z)) else ('B' if le(g, B) else ('alt3' if any(le(g, d) for d in dA) else 'FAIL'))
                        note('%s: KG3 moving component of s-a: %s' % (tag, k))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
