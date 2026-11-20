"""c2-chain-path (2026-11-20): why the trigger decision of StepSide agrees in M and N = M[n] at the counted links of the path
(and at the step of r for c0).  At a counted link a -> b: va = v_M(a) (= v_N(a)), acc = spArg(va, 0, sum of the earlier o),
o_M(b) = psi_sb(y), o_N(b) = psi_sb'(y').  Trigger = (acc < y) and (psi_va(0) < psi_sb(y)).
Counted: the kind of b (count source / bump source / q - 1), sb = sb', the two conjuncts in M and in N, and, for the first
conjunct, the top-level summand index i where acc and y first differ against the index j of the first summand where y and y'
differ (i < j: decided before the cut; i = j: at the cut summand; i > j: after it).  At i = j, with acc_i = psi_p(u) and
y_i = psi_w(t), y'_i = psi_w'(t'): whether the comparison is decided by the subscript (p vs w) or by the argument (p = w), where
y'_i differs from y_i (subscript / argument), p vs w', and whether acc_i < y'_i.  Right end: whether the first changed summand
of y is its last summand and y' has the same number of summands; and whether that summand is high (>= Omega_{sb+1}).
With y = P + t, y' = P + t' (the right end): (A) acc < y implies acc <= P; (S) t >= Omega_{sb+1} implies t' >= Omega_{sb+1};
and where t' differs from t (subscript / argument / t' = Omega_s').  For a high t: the number of summands of y, whether
acc = 0, whether the list of earlier counted children is empty, acc vs P, and the trigger in M; when acc != 0, whether the last
earlier counted child d has o_M(d) = o_M(b), and acc vs y.  For the route to AccLePHi (at every step with earlier counted
children): (I) psi_V(0) < o(d) for every earlier d, and the state X_j after the j-th earlier child is at least the high part of
its argument y_j (the summands >= Omega_{s_j + 1}); (II) for the last earlier d against b: the subscripts (s_d = s_b or s_d > s_b)
and, when equal, y_d >= y.
usage: nice -n 15 python3 probe_trigger.py nmax file.json [...]"""
import sys, os, json, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..'))
sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
from probe_c2res import A, trio, mstr
from probe_inv3_prefix import Z, lt, sumN, spa
def summ(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out
def firstdiff(u, w):
    a, b = summ(u), summ(w)
    for i in range(min(len(a), len(b))):
        if a[i] != b[i]: return i
    return min(len(a), len(b))
def cmpT(a, b): return '<' if lt(a, b) else ('=' if a == b else '>')
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(k, info):
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        k = q - 1; sq = CN.v(q)
        path = []; i = k
        while i is not None and i != c0 and i > r: path.append(i); i = C.e.par(0, i)
        if i != c0 or c0 == k: continue
        path = [c0] + path[::-1]
        links = []; pos = 0; kind = {}
        while pos < len(path) - 1:
            a, b = path[pos], path[pos + 1]
            if C.CL(a) and C.CL(a)[-1] == b and CN.CL(a) and CN.CL(a)[-1] == b:
                links.append((a, b)); kind.setdefault(a, 'count source'); pos += 1; continue
            kind.setdefault(a, 'bump source'); pos += 2
        kind[k] = 'q-1'
        steps = [('link', a, b, C.CL(a)[:-1]) for a, b in links] + [('root', r, c0, C.CL(r)[:-1])]
        for tag, a, b, pre in steps:
            va = C.v(a); acc = spa(va, sumN([C.o(d) for d in pre]))
            if pre:
                from probe_inv3_prefix import split, succ
                ok1 = all(lt((va, Z, Z), C.o(d)) for d in pre)
                ok2 = True
                for jj in range(1, len(pre) + 1):
                    Xj = spa(va, sumN([C.o(d) for d in pre[:jj]])); sj, yj, _ = C.o(pre[jj - 1])
                    hij = split(yj, (succ(sj), Z, Z))[0]
                    if lt(Xj, hij): ok2 = False
                sd, yd, _ = C.o(pre[-1]); sb0, yb0, _ = C.o(b)
                rel = 'same subscript, y_d >= y %s' % (not lt(yd, yb0)) if sd == sb0 else ('s_d > s_b' if lt(sb0, sd) else 's_d < s_b')
                note('%s with earlier counted children: (I) psi_V(0) < o(d) for all %s, X_j >= high part of y_j for all %s; (II) %s' % (
                    tag, ok1, ok2, rel), (n, a, b))
                SYb = summ(yb0)
                if SYb and not lt(SYb[-1], (succ(sb0), Z, Z)):
                    note('%s with earlier counted children and a high last summand: (II) %s; psi_V(0) < o(last d) %s; v(a) < v(b) %s' % (
                        tag, rel, lt((va, Z, Z), C.o(pre[-1])), lt(va, C.v(b))), (n, a, b))
            sb, y, _ = C.o(b); sb2, y2, _ = CN.o(b)
            m1, m2 = lt(acc, y), lt((va, Z, Z), (sb, y, Z))
            n1, n2 = lt(acc, y2), lt((va, Z, Z), (sb2, y2, Z))
            kb = kind.get(b, 'other') if tag == 'link' else 'c0 (root step)'
            note('%s: b %s, sb = sb\' %s, va %s sb, va %s sb\'; M: acc<y %s, psi<psi %s; N: acc<y\' %s, psi<psi %s' % (
                tag, kb, sb == sb2, cmpT(va, sb), cmpT(va, sb2), m1, m2, n1, n2), (n, a, b))
            if y != y2:
                i0, j0 = firstdiff(acc, y), firstdiff(y, y2)
                note('%s: acc vs y decided at summand %s the first changed summand of y; acc<y %s' % (
                    tag, '<' if i0 < j0 else ('=' if i0 == j0 else '>'), m1), (n, a, b))
                SA, SY, SY2 = summ(acc), summ(y), summ(y2)
                from probe_inv3_prefix import succ
                note('%s: right end: the first changed summand of y is its last %s, same number of summands %s, that summand high %s' % (
                    tag, j0 == len(SY) - 1, len(SY) == len(SY2), j0 < len(SY) and not lt(SY[j0], (succ(sb), Z, Z))), (n, a, b))
                if j0 == len(SY) - 1 and len(SY) == len(SY2):
                    P = sumN(SY[:-1]); t, t2 = SY[-1], SY2[-1]
                    hiT = not lt(t, (succ(sb), Z, Z)); hiT2 = not lt(t2, (succ(sb), Z, Z))
                    where = 'Omega_s\'' if t2 == (sq, Z, Z) else ('subscript' if t[0] != t2[0] else 'argument')
                    if hiT:
                        note('%s: high t: summands of y %d, acc = 0 %s, no earlier counted children %s, acc %s P, acc < y %s' % (
                            tag, len(SY), acc == Z, len(pre) == 0, cmpT(acc, P), m1), (n, a, b))
                        if acc != Z:
                            note('%s: high t, acc != 0: o_M(last earlier counted child) = o_M(b) %s, acc %s y' % (
                                tag, C.o(pre[-1]) == C.o(b), cmpT(acc, y)), (n, a, b))
                    note('%s: (A) acc < y -> acc <= P %s; (S) t high -> t\' high %s; t\' differs from t in %s, t high %s' % (
                        tag, (not m1) or not lt(P, acc), (not hiT) or hiT2, where, hiT), (n, a, b))
                if i0 == j0 and i0 < len(SA) and i0 < len(SY) and i0 < len(SY2):
                    (p_, u_, _), (w_, t_, _), (w2, t2, _) = SA[i0], SY[i0], SY2[i0]
                    note('%s at the cut summand: decided by %s, y_i changes in %s, p %s w, p %s w\', acc_i<y_i %s, acc_i<y\'_i %s' % (
                        tag, 'subscript' if p_ != w_ else 'argument', 'subscript' if w_ != w2 else 'argument',
                        cmpT(p_, w_), cmpT(p_, w2), lt(SA[i0], SY[i0]), lt(SA[i0], SY2[i0])), (n, a, b))
    return cnt, ex
def work(args):
    batch, nmax = args; tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M, nmax); tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    return tot, exs
if __name__ == '__main__':
    from multiprocessing import Pool
    nmax = int(sys.argv[1]); mats = []; seen = set()
    for f in sys.argv[2:]:
        for m in json.load(open(f)):
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            kk = tuple(map(tuple, m))
            if kk not in seen: seen.add(kk); mats.append(kk)
    tot = collections.Counter(); exs = {}
    with Pool(int(os.environ.get('NP', '6'))) as pool:
        for c, e in pool.imap_unordered(work, [(mats[i:i + 10], nmax) for i in range(0, len(mats), 10)]):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('distinct matrices', len(mats), 'nmax', nmax)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
    print('exit=0')
