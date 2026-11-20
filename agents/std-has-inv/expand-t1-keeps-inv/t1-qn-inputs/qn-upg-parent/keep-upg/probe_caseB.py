"""keep-upg (2026-11-20): the frames of the case (B) of KeepRow2 on a family: c a counted child of i with the row 1 of i, row 2 of i zero.
Whether c is the first child / the first counted child, v(c) = v(i), the trigger (y != 0, B < y) and the low part of y at Omega_{v(c)+1}.
usage: nice -n 15 python3 probe_caseB.py FAMILY.pkl"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, split, succ, spa, sumN
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def measure(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        M = [tuple(c) for c in M]
        if not M < SROT: continue
        C = Ctx(M)
        if not C.ok: continue
        for i in range(len(M)):
            if M[i][2] != 0 or M[i][1] == 0: continue
            cl = C.CL(i); ch = C.ch(i)
            for j, c in enumerate(cl):
                if M[c][1] != M[i][1]: continue
                s, y, _ = C.o(c)
                same = C.v(c) == C.v(i)
                B = spa(C.v(i), sumN([C.o(d) for d in cl[:j]]))
                trig = y != Z and lt(B, y)
                lo = split(y, (succ(s), Z, Z))[1] if y != Z else Z
                k = 'case B frame: c first child %s, first counted %s, v(c)=v(i) %s, y!=0 and B<y %s, low(y)=0 %s' % (ch[0] == c, j == 0, same, trig, lo == Z)
                cnt[k] += 1
                if k not in ex or len(M) < len(ex[k]): ex[k] = M
    return cnt, ex
data = pickle.load(open(sys.argv[1], 'rb'))
tot = collections.Counter(); best = {}
with Pool(6) as pool:
    for c, e in pool.imap_unordered(measure, [data[i:i + 500] for i in range(0, len(data), 500)]):
        tot.update(c)
        for k, v in e.items():
            if k not in best or len(v) < len(best[k]): best[k] = v
for k, v in sorted(tot.items()): print(v, k)
for k, v in sorted(best.items()):
    if 'v(c)=v(i) True, y!=0 and B<y True' in k: print('EX', k, ''.join('(%d,%d,%d)' % c for c in v))
