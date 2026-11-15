"""probe4: the relation from the matrix.  V' = add VM W with VM = v_M(r) and W = 1 or last(v_N(q)) (Lean: vx_eq);
V = VM for n >= 3 (vr_N), V <= VM for n = 2 (vr_take_le).
Counts per guarded column i with a counted child (n = 2, 3):
  shape of (V, VM, V'), and for every summand q of V' absorbed in f(a) = add V' (sh A) with nonempty comps u q at a frame level u:
  the source of q (a summand of VM, or W), lev q = 0 or > 0, lev h against V (h = head (sh A)), and how comps u q is dominated."""
from common import *
def pfx_len(x, y):
    sx, sy = summ(x), summ(y); k = 0
    while k < len(sx) and k < len(sy) and sx[k] == sy[k]: k += 1
    return k
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    VM = C.v(r); q0 = C.e.par(0, x)
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    for n in (2, 3):
        seen = set()
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            if i in seen: continue
            seen.add(i)
            if i == r:
                up = CN.upg(r + L)
                W = ONE if up is None else last(CN.v(up))
                note('root: n=%d V=VM:%s V<=VM:%s V2=add(VM,W):%s upg=%s upg_is_q:%s P1(x)=r:%s' % (
                    n, V == VM, le(V, VM), V2 == Y.add(VM, W), up is not None, up is None or up == q0, C.e.par(1, x) == r))
            fa = shf(V, V2, a)
            kf = pfx_len(V2, fa); sV2 = summ(V2)
            if kf == len(sV2): continue
            h = summ(fa)[kf]; sVM = summ(VM)
            levh = 'levh>V' if lt(V, h[0]) else ('levh=V' if h[0] == V else 'levh<V')
            for pos in range(kf, len(sV2)):
                q = sV2[pos]
                src = 'W' if pos == len(sV2) - 1 else ('VM' if q in sVM else '??')
                for u in us:
                    cq = comps(u, q)
                    if not cq or all(g == Z for g in cq): continue
                    cfa = comps(u, fa)
                    om = all(le(g, (fa, Z, Z)) for g in cq)
                    lit = all(g in cfa for g in cq)
                    ok = all(le(g, (fa, Z, Z)) or any(le(g, d) for d in cfa) for g in cq)
                    note('ABS n=%d src=%s levq=0:%s levq=levh:%s %s u=0:%s | allOm:%s allLit:%s ok:%s' % (
                        n, src, q[0] == Z, q[0] == h[0], levh, u == Z, om, lit, ok),
                         (i, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'fa', T(fa), 'q', T(q)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
