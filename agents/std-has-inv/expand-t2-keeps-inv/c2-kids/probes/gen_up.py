"""Generate standard C2 frames in the upgrade case (upg M (c0-1) = c0) off the shape C2Len1, which the 86 sets do not
contain, and test field 1 of T2C2Kids6 and the region claim:
  every call (b, i), i < q, i != r, whose value differs between M and N = M[n] satisfies  s1 <= i  or  (b, i) = (o, c0),
  where s1 is the last child of c0.
Construction from a recorded C2 frame M = P ++ [r] ++ ... ++ Qb (Qb = the block of q, ending with x):
  B = Qb ++ T with a random tail T (columns below q) whose last column upgrades to the next sibling,
  M' = P ++ [r] ++ D ++ B ++ Qb with D = B or B with a longer tail (standardness is checked by yaBMS).
usage: gen_up.py <seed> <tries>"""
import sys, json, random, collections
from c2lib import *
seed = int(sys.argv[1]); tries = int(sys.argv[2])
random.seed(seed)
rows = json.load(open('c2_frames.json'))
stdc = {}
def isstd(M):
    k = tuple(M)
    if k not in stdc: stdc[k] = std(M)
    return stdc[k]
def rand_tail(P, a, e1c, maxlen):
    """random standard continuation T of P by columns of row 0 > a + 1 (all candidate columns are tried in random
    order at each position)."""
    T = []
    n = random.randint(1, maxlen)
    while len(T) < n:
        prev = (T[-1][0] if T else P[-1][0])
        cands = [(d, e1, e2) for d in range(a + 2, prev + 2) for e1 in range(0, e1c + 2) for e2 in (0, 1)
                 if not (e1 == 0 and e2 == 1)]
        random.shuffle(cands)
        for c in cands:
            if isstd(P + T + [c]): T.append(c); break
        else: break
    return T
cnt = collections.Counter(); ex = {}; found = {}
def note(k, M, info=None):
    cnt[k] += 1
    if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
def test(M):
    if tuple(M) in found: return
    if not (M < SRO) or not isstd(M): cnt['cand not std'] += 1; return
    fr = c2frame(M)
    if fr is None or fr['c0'] is None: cnt['cand not C2'] += 1; return
    found[tuple(M)] = 1
    cnt['C2 frames'] += 1
    if not fr['up']: cnt['not upgrade case'] += 1; return
    if fr['len1']: cnt['upgrade, C2Len1'] += 1; return
    C = fr['C']; c0 = fr['c0']; q = fr['q']
    note('UP', M)
    s1 = C.ch(c0)[-1]
    bj = [j_ for j_ in C.ch(c0) if M[j_] == C.e.bump(c0)]
    note('UP #bump children of c0 = %d' % min(len(bj), 3), M)
    note('UP len(Lc0) = %d' % min(len(fr['Lc0']), 3), M)
    note('UP upg(q-1)=q: %s' % (C.upg(q - 1) == q), M)
    note('UP c0 is the child of r just before q: %s' % (C.ch(fr['r'])[-2] == c0), M)
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N unresolved'] += 1; continue
        f1 = all(CN.o(d) == C.o(d) for d in fr['Lc0'])
        note('UP field1 = %s' % f1, M, (n, fr['r'], q, c0))
        chg = [(k, i) for i in range(q) for k in 'ov'
               if (CN.o(i) if k == 'o' else CN.v(i)) != (C.o(i) if k == 'o' else C.v(i)) and i > fr['r']]
        reg = all(i >= s1 or (k == 'o' and i == c0) for k, i in chg)
        note('UP region = %s' % reg, M, (n, fr['r'], q, c0, s1, chg[:8]))
        note('UP changed calls in (r, q): %s' % ('some' if chg else 'none'), M, (n, chg[:8]))
        note('UP vN(c0) = vM(c0): %s' % (CN.v(c0) == C.v(c0)), M, (n,))
        note('UP oN(c0) = oM(c0): %s' % (CN.o(c0) == C.o(c0)), M, (n,))
        f2 = None
        if C.CL(c0):
            oN, oM = CN.o(c0), C.o(c0)
            if oN[1] != Z: f2 = (oM[0] == oN[0] and le(oN[1], oM[1]))
        note('UP field2 = %s' % f2, M, (n, fr['r'], q, c0))
for t in range(tries):
    row = random.choice(rows)
    M = [tuple(c) for c in row['M']]; r = row['r']; q = row['q']
    if len(M) > 60: continue
    P = M[:r + 1]; Qb = M[q:]; a = M[r][0]; e1c = M[q][1]
    T = rand_tail(P + Qb, a, e1c, random.choice([1, 2, 3, 5, 8]))
    if not T: cnt['no tail'] += 1; continue
    B = Qb + T
    T2 = rand_tail(P + B, a, e1c, 3)
    test(P + B + B + Qb)
    test(P + B + T2 + B + Qb)
    test(P + B + T2 + B + T2 + B + Qb)
    test(P + B + B + B + Qb)
    test(P + M[r + 1:q] + B + B + Qb)
print('seed', seed, 'tries', tries, 'distinct C2 frames found', len(found))
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()):
    if 'False' in k or k == 'UP': print('EX', k, v)
json.dump([[list(c) for c in M] for M in found], open('gen_up_%d.json' % seed, 'w'))
