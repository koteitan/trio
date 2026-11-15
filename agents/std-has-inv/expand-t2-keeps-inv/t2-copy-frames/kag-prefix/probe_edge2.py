"""probe_edge2: why KAEdge holds. Per (root, level) with a lost summand q of V (not in V') that has a nonzero
component at u:  W = last V';  lev W against V (lt / eq / gt);  all g <= Omega_V;  all g <= Omega_{lev W};
all g < W;  whether u = 0;  lev q."""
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
        done = set()
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            sV, sV2 = summ(V), summ(V2); W = last(V2)
            lost = [q for q in sV if q not in sV2]
            if not lost: break
            for u in us:
                if u in done: continue
                done.add(u)
                gs = [g for q in lost for g in comps(u, q) if g != Z]
                if not gs: continue
                lw = 'levW>V' if lt(V, W[0]) else ('levW=V' if W[0] == V else 'levW<V')
                note('%s allOmV=%s allOmLevW=%s all<W=%s u=0:%s levq=0:%s' % (
                    lw, all(le(g, (V, Z, Z)) for g in gs), all(le(g, (W[0], Z, Z)) for g in gs),
                    all(lt(g, W) for g in gs), u == Z, all(q[0] == Z for q in lost)),
                    (n, 'u', T(u), 'V', T(V), 'V2', T(V2)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
