"""c1-arg-chain (2026-12-11): at the frame (c, b) where the chain stops below the first frame (depth >= 1), is b in
D = DepS M {v(q)} (the false part), and by which rule: vpar (P_1(b) in D), vupg (row 2 of b is 0 and b upgrades to a
column of D: q, or another one, with its rule), vbump (row 2 of b nonzero, a bump child j of b with a child in the true
part of D).  Also the depth of the stop, P_1(b) (c / r / strictly between r and c / above r) and whether v_T(b) = v_M(b) (T = M.take x).  Examples printed.
usage: nice -n 15 python3 probe_x1stopDep.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, Z, lt, spa, sumN, SROT


def deps(C, M, q):
    """The least DepS M {(false, q)}: (false part, true part, the rule of each false column)."""
    n = len(M); Df = {q}; Dt = set(); rule = {q: 'seed'}
    ch = [C.ch(i) for i in range(n)]
    changed = True
    while changed:
        changed = False
        for i in range(n):
            if i in Df and i not in Dt:
                Dt.add(i); changed = True
            if i not in Dt and any(C.counted(i, d) and d in Dt for d in ch[i]):
                Dt.add(i); changed = True
            if i in Df or M[i][1] == 0: continue
            m = C.e.par(1, i)
            if m is not None and m in Df:
                Df.add(i); rule[i] = 'vpar'; changed = True; continue
            k = C.upg(i)
            if M[i][2] == 0 and k is not None and k in Df:
                Df.add(i); rule[i] = 'vupg->' + ('q' if k == q else 'other(%s)' % rule[k]); changed = True; continue
            if M[i][2] != 0 and any(M[j] == C.e.bump(i) and any(k2 in Dt for k2 in ch[j]) for j in ch[i]):
                Df.add(i); rule[i] = 'vbump'; changed = True
    return Df, Dt, rule


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    if not M < SROT: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if clM and clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    if not clM: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    c = r; depth = 0
    while True:
        cl = C.CL(c)
        if not cl: break
        pre = cl[:-1]; b = cl[-1]
        V = C.v(c); B = spa(V, sumN([C.o(d) for d in pre]))
        oM = C.o(b)
        if lt(B, oM[1]) and lt((V, Z, Z), oM):
            c = b; depth += 1; continue
        if depth == 0: break
        Df, Dt, rule = deps(C, M, q)
        p = C.e.par(1, b)
        w = 'c' if p == c else 'r' if p == r else 'other'
        same = CT.v(b) == C.v(b)
        if w == 'other':
            a = c
            while a is not None and a != p and a != r: a = C.e.par(0, a)
            w = 'between r and c' if a == p else 'above r'
        key = 'depth %d; b in D %s; rule %s; P1(b) %s; row2(b) %d; v_T(b) = v_M(b) %s' % (
            depth, b in Df, rule.get(b, '-'), w, M[b][2], same)
        cnt[key] += 1
        if b in Df and not (w == 'c' or (w == 'r' and M[b][2] == 0)) and len(ex) < 3:
            ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'q', q, 'c', c, 'b', b, rule.get(b)))
        if b in Df and rule.get(b) == 'vbump' and len(ex) < 3:
            ex.append((len(M), ''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'q', q, 'c', c, 'b', b, 'vbump'))
        break
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = []
    with Pool(npr) as pool:
        for cc, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(cc); exs.extend(e)
    for kk, v in sorted(tot.items()): print(v, kk)
    for e in sorted(exs, key=lambda e: e[0])[:3]: print('EX', e)
