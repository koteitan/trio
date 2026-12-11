"""c2-chain-path (2026-12-11): why v(d) = v(b) at the instances of hiSame and RootHiSame.  On the path from an untopped c0
down to q - 1 with counted links a -> b (CL_M(a) ends with b), and at the root step r -> c0: when b has earlier counted
siblings (d the last of them), b != q - 1, CL_M(b) != [] (links only) and the last summand of the argument of o_M(b) is high
(>= Omega_{v(b)+1}).  Counted: v(d) vs v(b); row 2 of d and b; P_1(d) = P_1(b); col d = col b; for row 2 zero the upgrade
targets (same column / same value); for row 2 nonzero whether the bump parts bumpW(d), bumpW(b) agree.  For row 2 zero also: whether b upgrades to its parent a,
whether the target is below b, v(a) = v(b), and whether the argument of o(d) is nonzero.  For row 2 nonzero also: the numbers of bump children and whether they are leaves.
With G as the first argument: at the root steps, the bump grandchildren of d and c0 paired in order (columns, upgrade
targets relative to c0 and r, o).
With Q: at the root steps, v(d) against v(q), and whether a column between d and c0 upgrades to c0.
With R: at the links, whether a = c0 and P_1(b) = r (the situation of anchor_le_nonbump).
With B: at the root steps, the bump children of d and c0 and their children (leaves, same P_1, same upgrade target).
With C: at the root steps, the subtrees of the paired bump children of d and c0 as copies (columns, P_1 and upgrade
targets inside at the same offset or the same outside column, isUpg; upgrades into them from outside; the outside targets).
With P: at all steps with earlier counted children and CL(b) != [] (links: b != q - 1), the value premise (high last
summand of arg(b)) against the shape P_1(lc) = b for the last counted child lc of b.
usage: nice -n 15 python3 probe_hiwhy.py [G|Q|R|B|C|P] file.json|file.pkl [...]"""
import sys, os, json, pickle, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..'))
sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
from probe_c2res import mstr
from probe_inv3_prefix import Z, lt, succ


def summ(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out


def cmpT(a, b): return '<' if lt(a, b) else ('=' if a == b else '>')


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    if C.e.topped(c0): return cnt, ex
    k = q - 1
    path = []; i = k
    while i is not None and i != c0 and i > r: path.append(i); i = C.e.par(0, i)
    if i != c0 or c0 == k: return cnt, ex
    path = [c0] + path[::-1]
    steps = [('root', r, c0)]
    for a, b in zip(path, path[1:]):
        if C.CL(a) and C.CL(a)[-1] == b: steps.append(('link', a, b))
    for tag, a, b in steps:
        cl = C.CL(a)
        if b not in cl: continue
        pre = cl[:cl.index(b)]
        if not pre: continue
        if tag == 'link' and (b == k or not C.CL(b)): continue
        sb, yb, _ = C.o(b); S = summ(yb)
        if len(sys.argv) > 1 and sys.argv[1] == 'P':
            if not C.CL(b): continue
            lc = C.CL(b)[-1]
            high = bool(S) and not lt(S[-1], (succ(sb), Z, Z))
            key = '%s: high %s; P_1(lc) = b %s; e1(lc) > e1(b) %s; last summand = o(lc) %s' % (
                tag, high, C.e.par(1, lc) == b, M[lc][1] > M[b][1], S[-1] == C.o(lc) if S else None)
            if tag == 'root':
                llc = C.CL(lc)[-1] if C.CL(lc) else None
                key += '; upg(lc) = c0 %s; col(lc) = (e0(c0)+1, e1(c0), 0) %s; v(lc) = v(c0) %s; CL(lc) != [] %s; P_1(last counted child of lc) = lc %s; arg(c0) = arg(lc) %s; |CL(c0)| %d' % (
                    C.e.upg(lc) == b, M[lc] == (M[b][0] + 1, M[b][1], 0), C.v(lc) == C.v(b), llc is not None,
                    llc is not None and C.e.par(1, llc) == lc, C.o(b)[1] == C.o(lc)[1], len(C.CL(b)))
            cnt[key] += 1
            if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), 'a', a, 'b', b, 'd', pre[-1])
            continue
        if not S or lt(S[-1], (succ(sb), Z, Z)): continue
        d = pre[-1]
        rd, rb = M[d][2], M[b][2]
        key = '%s: v(d) %s v(b); row 2 (d, b) (%d, %d); P_1 same %s; col same %s' % (
            tag, cmpT(C.v(d), C.v(b)), min(rd, 1), min(rb, 1), C.e.par(1, d) == C.e.par(1, b), M[d] == M[b])
        if rd == 0 and rb == 0:
            ud, ub = C.upg(d), C.upg(b)
            key += '; upg targets: same column %s, same value %s; upg(b) = a %s, upg(b) < b %s; v(a) = v(b) %s; arg(d) != 0 %s' % (
                ud == ub, (C.v(ud) if ud is not None else None) == (C.v(ub) if ub is not None else None),
                ub == a, ub is not None and ub < b, C.v(a) == C.v(b), C.o(d)[1] != Z)
            if len(sys.argv) > 1 and sys.argv[1] == 'R' and tag == 'link':
                key = 'link: a = c0 %s; P_1(b) = r %s; P_1(d) = r %s; d has the column of b %s; CL(d) != [] %s; CL(b) != [] %s' % (
                    a == c0, C.e.par(1, b) == r, C.e.par(1, d) == r, M[d] == M[b], bool(C.CL(d)), bool(C.CL(b)))
        elif rd and rb:
            def bkids(c): return [j for j in C.ch(c) if M[j] == C.e.bump(c)]
            bd_, bb_ = bkids(d), bkids(b)
            key += '; bumpW same %s; bump children (d, b) (%d, %d); bump children of d leaves %s, of b leaves %s' % (
                C.bumpW(d) == C.bumpW(b), len(bd_), len(bb_), all(not C.ch(j) for j in bd_), all(not C.ch(j) for j in bb_))
            if len(sys.argv) > 1 and sys.argv[1] == 'G' and tag == 'root' and len(bd_) == len(bb_):
                def rel(u):
                    if u is None: return 'none'
                    if u == b: return 'c0'
                    if C.e.par(0, u) == a and u > b: return 'a later child of r'
                    if u == a: return 'r'
                    if u > b: return 'other after c0'
                    return 'other'
                parts = []
                for jd, jb in zip(bd_, bb_):
                    gd, gb = C.ch(jd), C.ch(jb)
                    if len(gd) != len(gb): parts.append('grandchildren %d vs %d' % (len(gd), len(gb))); continue
                    for kd, kb in zip(gd, gb):
                        parts.append('col same %s, upg of d-side to %s, of c0-side to %s, row 2 (%d, %d), o same %s, v(targets) same %s' % (
                            M[kd] == M[kb], rel(C.upg(kd)), rel(C.upg(kb)), M[kd][2], M[kb][2], C.o(kd) == C.o(kb),
                            (C.v(C.upg(kd)) if C.upg(kd) is not None else None) == (C.v(C.upg(kb)) if C.upg(kb) is not None else None)))
                key = 'root grandchildren: ' + ' | '.join(parts)
            if len(sys.argv) > 1 and sys.argv[1] == 'B' and tag == 'root':
                def bk(c): return [j for j in C.ch(c) if M[j] == C.e.bump(c)]
                jd, jb = bk(d), bk(b)
                parts = ['bump children %d, %d; the same positions among the children %s' % (
                    len(jd), len(jb), [C.ch(d).index(j) for j in jd] == [C.ch(b).index(j) for j in jb])]
                for x, y in zip(jd, jb):
                    gx, gy = C.ch(x), C.ch(y)
                    parts.append('grandchildren %d, %d, columns same %s, leaves %s, P_1 same %s, upg same %s' % (
                        len(gx), len(gy), [M[t] for t in gx] == [M[t] for t in gy],
                        all(not C.ch(t) for t in gx + gy),
                        len(gx) == len(gy) and all(C.e.par(1, s1) == C.e.par(1, s2) for s1, s2 in zip(gx, gy)),
                        len(gx) == len(gy) and all(C.upg(s1) == C.upg(s2) for s1, s2 in zip(gx, gy))))
                key = 'root bump: ' + ' | '.join(parts)
            if len(sys.argv) > 1 and sys.argv[1] == 'C' and tag == 'root':
                nM = len(M)
                def sub_end(j):
                    e = j + 1
                    while e < nM and M[e][0] > M[j][0]: e += 1
                    return e
                ups = {}
                for kk in range(nM):
                    u = C.e.upg(kk)
                    if u is not None: ups.setdefault(u, []).append(kk)
                def bk(c): return [j for j in C.ch(c) if M[j] == C.e.bump(c)]
                def outname(i):
                    return 'd' if i == d else 'c0' if i == b else 'r' if i == r else '<r' if i < r else 'r<_<d' if i < d else 'other'
                parts = []
                for x, y in zip(bk(d), bk(b)):
                    xe, ye = sub_end(x), sub_end(y); sz = xe - x
                    if xe - x != ye - y: parts.append('sizes differ'); continue
                    def rel(i, lo, hi):
                        if i is None: return ('none',)
                        return ('in', i - lo) if lo <= i < hi else ('out', i)
                    cols = all(M[x + t] == M[y + t] for t in range(sz))
                    p1 = all(rel(C.e.par(1, x + t), x, xe) == rel(C.e.par(1, y + t), y, ye) for t in range(sz))
                    up = all(rel(C.e.upg(x + t), x, xe) == rel(C.e.upg(y + t), y, ye) for t in range(sz))
                    iu = all(bool(ups.get(x + t)) == bool(ups.get(y + t)) for t in range(sz))
                    into = sorted(set(('d' if lo == x else 'c0') for lo, hi in [(x, xe), (y, ye)]
                                      for t in range(lo, hi) for kk in ups.get(t, []) if not lo <= kk < hi))
                    sides = [(x, xe), (y, ye)]
                    p1o = sorted(set(outname(C.e.par(1, t)) for lo, hi in sides for t in range(lo, hi)
                                     if C.e.par(1, t) is not None and not lo <= C.e.par(1, t) < hi))
                    upo = sorted(set(outname(C.e.upg(t)) for lo, hi in sides for t in range(lo, hi)
                                     if C.e.upg(t) is not None and not lo <= C.e.upg(t) < hi))
                    parts.append('cols %s, P_1 %s, upg %s, isUpg %s; upgrades into it from outside %s; P_1 outside %s; upg outside %s' % (
                        cols, p1, up, iu, into, p1o, upo))
                # the Lean field RootHiCopy literally: col d = col c0, row 2 of c0 nonzero, Forall2 BumpPairCopy
                def subcopy(a1, a2):
                    e1_, e2_ = sub_end(a1), sub_end(a2); sz = e1_ - a1
                    if e2_ - a2 != sz: return False
                    def corr(i, j):
                        if i is None or j is None: return i is None and j is None
                        return i == j or (a1 <= i < a1 + sz and j - a2 == i - a1)
                    for t in range(sz):
                        if M[a1 + t] != M[a2 + t]: return False
                        L1 = [c - a1 for c in C.ch(a1 + t)]; L2 = [c - a2 for c in C.ch(a2 + t)]
                        if L1 != L2 or any(not 0 <= u < sz for u in L1): return False
                        if bool(ups.get(a1 + t)) != bool(ups.get(a2 + t)): return False
                        if C.e.topped(a1 + t) != C.e.topped(a2 + t): return False
                        if not corr(C.e.par(1, a1 + t), C.e.par(1, a2 + t)): return False
                        if not corr(C.e.upg(a1 + t), C.e.upg(a2 + t)): return False
                    return sz >= 1
                chd, chc = C.ch(d), C.ch(b)
                f2 = len(chd) == len(chc) and all(
                    ((M[a1] == C.e.bump(d)) == (M[a2] == C.e.bump(b))) and (M[a1] != C.e.bump(d) or subcopy(a1, a2))
                    for a1, a2 in zip(chd, chc))
                lean = M[d] == M[b] and M[b][2] != 0 and f2
                key = 'root copy: RootHiCopy %s; children (d, c0) %d, %d; ' % (lean, len(chd), len(chc)) + ' | '.join(parts)
            if len(sys.argv) > 1 and sys.argv[1] == 'Q' and tag == 'root':
                key = 'root: v(d) %s v(q); col d = col q %s; v(c0) %s v(q); the other target of the d-side is c0 %s' % (
                    cmpT(C.v(d), C.v(q)), M[d] == M[q], cmpT(C.v(b), C.v(q)),
                    any(C.upg(x) == b for x in range(d, b)))
            if len(sys.argv) > 1 and sys.argv[1] == 'G' and tag == 'root':
                def sub(c):
                    out = [c]; j = c + 1
                    while j < len(M) and C.e.par(0, j) is not None and j > c:
                        p = j
                        while p is not None and p > c: p = C.e.par(0, p)
                        if p != c: break
                        out.append(j); j += 1
                    return out
                Sd, Sb = sub(d), sub(b)
                same = len(Sd) == len(Sb) and all(M[x] == M[y] for x, y in zip(Sd, Sb))
                off = b - d
                def tmap(x, u):
                    if u is None: return 'none'
                    if u in Sd: return 'inside (shifted)' if C.upg(x + off) == u + off else 'inside (not shifted)'
                    return 'outside, same target' if C.upg(x + off) == u else 'outside, other target'
                tg = collections.Counter(tmap(x, C.upg(x)) for x in Sd) if same else {}
                key = 'root subtree copy: same columns %s (sizes %d, %d); upgrades from the d-side: %s; P_1 outside the same %s' % (
                    same, len(Sd), len(Sb), dict(sorted(tg.items())),
                    same and all((C.e.par(1, x) == C.e.par(1, x + off)) or (C.e.par(1, x) in Sd and C.e.par(1, x + off) == C.e.par(1, x) + off) for x in Sd))
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), 'a', a, 'b', b, 'd', d)
    return cnt, ex


if __name__ == '__main__':
    mats = []; seen = set()
    for f in [a for a in sys.argv[1:] if a not in ('G', 'Q', 'R', 'B', 'C', 'P')]:
        src = pickle.load(open(f, 'rb')) if f.endswith('.pkl') else json.load(open(f))
        for m in src:
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            kk = tuple(map(tuple, m))
            if kk not in seen: seen.add(kk); mats.append(kk)
    tot = collections.Counter(); exs = {}
    from multiprocessing import Pool
    with Pool(5) as pool:
        for c, e in pool.imap_unordered(measure, mats, chunksize=20):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('distinct matrices', len(mats))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
