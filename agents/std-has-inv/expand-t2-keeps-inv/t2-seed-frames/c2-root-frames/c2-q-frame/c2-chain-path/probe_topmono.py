"""c2-chain-path (2026-11-20): is the shape fact of the leaf a general property of siblings?  (1) same-column siblings c < c2:
whether c2 topped implies c topped; (2) an uncounted child c2 (upgrade target of c2 - 1, topped) and the last counted child c
before it: whether c is topped.  usage: nice -n 15 python3 probe_topmono.py FAMILY.pkl"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']: sys.path.insert(0, p)
from probe_inv3_prefix import Ctx
from multiprocessing import Pool
def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        M = [tuple(c) for c in M]; C = Ctx(M)
        if not C.ok: continue
        for p in range(len(M)):
            ch = C.ch(p); cl = C.CL(p)
            for c2 in ch:
                if c2 in cl or not (C.upg(c2 - 1) == c2 and C.e.topped(c2)): continue
                before = [d for d in cl if d < c2]
                if not before: continue
                c = before[-1]
                between = [d for d in ch if c < d < c2]
                k = 'uncounted upgrade-target topped sibling c2, last counted child c before it: c topped %s, same column %s, children between %d' % (
                    C.e.topped(c), M[c] == M[c2], len(between))
                cnt[k] += 1
                if k not in ex or len(M) < len(ex[k]): ex[k] = M
            for i in range(len(ch)):
                for j in range(i + 1, len(ch)):
                    c, c2 = ch[i], ch[j]
                    if M[c] != M[c2]: continue
                    k = 'same-column siblings: later topped %s, earlier topped %s' % (C.e.topped(c2), C.e.topped(c))
                    cnt[k] += 1
                    if k not in ex or len(M) < len(ex[k]): ex[k] = M
    return cnt, ex
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); exs = {}
    with Pool(6) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 500] for i in range(0, len(data), 500)]):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or len(v) < len(exs[k]): exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, ''.join('(%d,%d,%d)' % c for c in v))
