"""Field 2 of T2C2Kids6 (= T2C2Kids7) on generated standard C2 frames (2026-11-15).
Construction as in gen_up.py, with longer random tails: from a recorded C2 frame M = P ++ [r] ++ ... ++ Qb,
  B = Qb ++ T,  M' = P ++ [r] ++ (blocks from {B, B ++ T2}) ++ Qb   (standardness by yaBMS).
For every generated C2 frame with CL M c0 != [] (any case of upg(c0-1)):
  field 2 at n = 2, 3;  whether o(c0) changes;  the length of the path q-1 -> c0;  whether c0 is topped;
  the trigger of c0 in the frame of r (state B' = spArg(v r, 0, sum o(Lc0))) in M and in N;
  whether N[:x+1] (= M with row 2 of the last column set to 0) has the same values as N below q.
usage: gen_f2.py <seed> <tries>"""
import sys, json, random, collections
from c2lib import *
from probe_inv3_prefix import sumN, spa
seed = int(sys.argv[1]); tries = int(sys.argv[2])
random.seed(seed)
rows = json.load(open('c2_frames.json'))
stdc = {}
def isstd(M):
    k = tuple(M)
    if k not in stdc: stdc[k] = std(M)
    return stdc[k]
def rand_tail(P, a, e1c, maxlen):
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
def plen(C, a, i):
    n = 0
    while i is not None and i > a: i = C.e.par(0, i); n += 1
    return n if i == a else -1
def test(M):
    if tuple(M) in found: return
    if not (M < SRO) or not isstd(M): cnt['cand not std'] += 1; return
    fr = c2frame(M)
    if fr is None or fr['c0'] is None: cnt['cand not C2'] += 1; return
    found[tuple(M)] = 1
    cnt['C2 frames'] += 1
    C = fr['C']; c0 = fr['c0']; q = fr['q']; r = fr['r']; x = fr['x']
    if fr['len1']: cnt['C2Len1'] += 1; return
    if not C.CL(c0): cnt['CL c0 empty'] += 1; return
    note('F2', M)
    pl = plen(C, c0, q - 1)
    note('F2 path length q-1 -> c0: %s' % (pl if pl < 5 else '5+'), M)
    note('F2 c0 topped: %s' % C.e.topped(c0), M)
    note('F2 upgrade case: %s' % fr['up'], M)
    a = C.v(r); Bp = spa(a, sumN([C.o(d) for d in fr['Lc0']]))
    sM, yM, _ = C.o(c0)
    trM = lt(Bp, yM) and lt((a, Z, Z), (sM, yM, Z))
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N unresolved'] += 1; continue
        sN, yN, _ = CN.o(c0)
        note('F2 n oN(c0)=oM(c0): %s' % (CN.o(c0) == C.o(c0)), M, (n,))
        if yN == Z: note('F2 n argN = 0', M, (n,)); continue
        f2 = (sM == sN and le(yN, yM))
        note('F2 n field2 = %s' % f2, M, (n, r, q, c0, Y.tstr(C.o(c0)), Y.tstr(CN.o(c0))))
        if CN.o(c0) != C.o(c0):
            note('F2 n changed, path length %s, field2 = %s' % (pl if pl < 5 else '5+', f2), M, (n, r, q, c0))
            trN = lt(Bp, yN) and lt((a, Z, Z), (sN, yN, Z))
            note('F2 n changed, trigger M %s -> N %s (B\' %s)' % (trM, trN, 'zero' if Bp == Z else 'nonzero'), M, (n, r, q, c0))
        if n == 2:
            N1 = N[:x + 1]; C1 = Ctx(N1)
            if C1.ok:
                same = all(C1.o(i) == CN.o(i) and C1.v(i) == CN.v(i) for i in range(q) if i != r)
                note('F2 N[:x+1] agrees with N below q (off r): %s' % same, M)
                note('F2 vN(q) = v_{N[:x+1]}(q): %s' % (C1.v(q) == CN.v(q)), M)
for t in range(tries):
    row = random.choice(rows)
    M = [tuple(c) for c in row['M']]; r = row['r']; q = row['q']
    if len(M) > 60: continue
    P = M[:r + 1]; Qb = M[q:]; a = M[r][0]; e1c = M[q][1]
    T = rand_tail(P + Qb, a, e1c, random.choice([2, 3, 5, 8, 12]))
    if not T: cnt['no tail'] += 1; continue
    B = Qb + T
    T2 = rand_tail(P + B, a, e1c, 4)
    for blocks in ([B], [B, B], [B + T2, B], [B + T2, B + T2, B], [B, B, B]):
        test(P + sum(blocks, []) + Qb)
    test(P + M[r + 1:q] + B + Qb)
    test(P + M[r + 1:q] + B + B + Qb)
print('seed', seed, 'tries', tries, 'distinct C2 frames found', len(found))
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()):
    if 'False' in k or k == 'F2': print('EX', k, v)
json.dump([[list(c) for c in M] for M in found], open('gen_f2_%d.json' % seed, 'w'))
