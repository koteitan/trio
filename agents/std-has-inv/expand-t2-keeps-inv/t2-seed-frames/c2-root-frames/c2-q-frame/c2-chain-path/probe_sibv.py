"""c2-chain-path (2026-12-11): is part (I) of RootHiSame a fact about every standard matrix?  Over every matrix of a set
(below SRO), every column p and adjacent counted children d < c of p (adjacent in CL(p)) with the same column and row 2
nonzero: v(d) against v(c), and where the last child of the last bump child of d upgrades to (c / between d and c /
after c / before d / no upgrade / no such child).  Part (I): if it does not upgrade to c or between, then v(d) = v(c).
usage: nice -n 15 python3 probe_sibv.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
from probe_inv3_prefix import Ctx, Z, lt
from probe_inv2 import SRO
SROT = [tuple(c) for c in SRO]


def mstr(M): return ''.join('(%d,%d,%d)' % t for t in M)


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SROT: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for p in range(len(M)):
        cl = C.CL(p)
        for d, c in zip(cl, cl[1:]):
            if M[d] != M[c] or M[d][2] == 0: continue
            vd, vc = C.v(d), C.v(c)
            rel = 'eq' if vd == vc else ('gt' if lt(vc, vd) else 'lt')
            bj = [j for j in C.ch(d) if M[j] == C.e.bump(d)]
            if not bj or not C.ch(bj[-1]): where = 'no such child'
            else:
                k = C.ch(bj[-1])[-1]; u = C.upg(k)
                where = 'no upgrade' if u is None else ('c' if u == c else ('between d and c' if d < u < c else ('after c' if u > c else 'before d')))
            key = 'v(d) %s v(c); upgrades to %s' % (rel, where)
            cnt[key] += 1
            if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), 'p', p, 'd', d, 'c', c)
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = {}
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k in sorted(exs): print('EX', k, exs[k])
