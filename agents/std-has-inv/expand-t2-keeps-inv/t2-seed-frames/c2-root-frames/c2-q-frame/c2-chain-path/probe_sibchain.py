"""c2-chain-path (2026-11-20): the shape of the C2 path when q - 1 is not below c0.  The children of r from c0 to q are
c0 = u_0 < u_1 < ... < u_m = q.  Counted, per C2 matrix: m; whether every u_i with 1 <= i < m is uncounted, an upgrade target of
u_i - 1 and topped; whether every block u_i (i < m) has the shape of BumpOne: children(u_i) = [u_i + 1] (its bump child),
children(u_i + 1) = [u_i + 2], u_i + 2 = u_{i+1} - 1; whether c0 is topped; and, for m = 1, whether q - 1 is below c0.
For the blocks also the fields of SibChain (V3C2Sib.lean): u_{i+1} = u_i + 3, upg(u_i + 2) = u_i + 3, P_1(u_i) = r, rows 1 and 2 of
u_i nonzero.
usage: nice -n 15 python3 probe_sibchain.py file.json [...]"""
import sys, os, json, collections
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..', '..', '..', '..', 'c2-root-rel'))
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
import probe_c2res as PR
from probe_c2res import mstr
def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(k, info):
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    us = [d for d in C.ch(r) if c0 <= d <= q]
    m = len(us) - 1
    mids = us[1:-1]
    midok = all((d not in C.CL(r)) and C.upg(d - 1) == d and C.e.topped(d) for d in mids)
    def block(u, nxt):
        return (C.ch(u) == [u + 1] and M[u + 1] == C.e.bump(u) and C.ch(u + 1) == [u + 2] and u + 2 == nxt - 1)
    blocks = all(block(us[i], us[i + 1]) for i in range(m))
    if C.e.topped(c0):
        sib = all(us[i + 1] == us[i] + 3 and C.upg(us[i] + 2) == us[i] + 3 and C.e.par(1, us[i]) == r and M[us[i]][1] != 0
                  and M[us[i]][2] != 0 for i in range(m))
        note('c0 topped: every block has the fields of SibChain %s (m = %d)' % (blocks and sib, m), (r, q, c0, us))
    i = q - 1
    while i is not None and i > c0: i = C.e.par(0, i)
    below = i == c0
    note('m = %d, middle children uncounted upgrade targets and topped %s, c0 topped %s, every block BumpOne-shaped %s, q - 1 below c0 %s' % (
        m, midok, C.e.topped(c0), blocks, below), (r, q, c0, us))
    return cnt, ex
if __name__ == '__main__':
    mats = []; seen = set()
    for f in sys.argv[1:]:
        for mm in json.load(open(f)):
            if isinstance(mm, dict): mm = mm.get('M') or mm.get('matrix')
            kk = tuple(map(tuple, mm))
            if kk not in seen: seen.add(kk); mats.append(kk)
    tot = collections.Counter(); exs = {}
    for M in mats:
        c, e = measure(M); tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('distinct matrices', len(mats))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
    print('exit=0')
