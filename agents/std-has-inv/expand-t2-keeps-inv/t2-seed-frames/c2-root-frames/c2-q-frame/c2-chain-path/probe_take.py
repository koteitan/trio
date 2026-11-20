"""c2-chain-path (2026-11-20): in case C2, do CL and topped of T = M.take x agree with those of M at r and at the children of r
from c0 to q (the form in which DecPShape2 of V3DecPSplit2.lean is stated)?  Also: is upg_M(x - 1) a child of r?
usage: nice -n 15 python3 probe_take.py file.json [...]"""
import sys, os, json, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
from probe_c2res import A
if __name__ == '__main__':
    mats = []; seen = set()
    for f in sys.argv[1:]:
        for m in json.load(open(f)):
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            kk = tuple(map(tuple, m))
            if kk not in seen: seen.add(kk); mats.append(kk)
    cnt = collections.Counter()
    for M in mats:
        M = [tuple(c) for c in M]
        fr = PR.c2(M)
        if fr is None: continue
        C, r, q, Lc0, c0 = fr
        x = len(M) - 1
        CT = A.ctx(M[:x])
        cnt['CL_T(r) = CL_M(r) %s' % (CT.CL(r) == C.CL(r))] += 1
        ws = [d for d in C.ch(r) if c0 <= d <= q]
        cnt['topped agrees at the children of r from c0 to q %s' % all(CT.e.topped(d) == C.e.topped(d) for d in ws)] += 1
        k = C.upg(x - 1)
        cnt['upg_M(x-1) is a child of r %s, is r %s, below q %s' % (k in C.ch(r), k == r, k is not None and k > q)] += 1
    for k, v in sorted(cnt.items()): print(v, k)
    print('exit=0')
