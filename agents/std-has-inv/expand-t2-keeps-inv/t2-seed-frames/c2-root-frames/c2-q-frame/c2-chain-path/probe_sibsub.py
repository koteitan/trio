"""c2-chain-path (2026-11-20): a candidate invariant for the single children of the sibling blocks: for adjacent children
a < b of a column, the subtree of b (its columns, as a list) is not lexicographically above the subtree of a.
usage: nice -n 15 python3 probe_sibsub.py FAMILY.pkl [...]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']: sys.path.insert(0, p)
from probe_inv3_prefix import Ctx
from multiprocessing import Pool
def subtree(C, M, t):
    e = t + 1
    while e < len(M):
        i = e
        while i is not None and i > t: i = C.e.par(0, i)
        if i != t: break
        e += 1
    return M[t:e]
def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        M = [tuple(c) for c in M]; C = Ctx(M)
        if not C.ok: continue
        for p in range(len(M)):
            ch = C.ch(p)
            for a, b in zip(ch, ch[1:]):
                Sa, Sb = subtree(C, M, a), subtree(C, M, b)
                k = 'adjacent siblings: subtree(b) <= subtree(a) %s' % (Sb <= Sa)
                cnt[k] += 1
                if Sb > Sa and (k not in ex or len(M) < len(ex[k])): ex[k] = M
    return cnt, ex
if __name__ == '__main__':
    tot = collections.Counter(); exs = {}
    for f in sys.argv[1:]:
        data = pickle.load(open(f, 'rb'))
        with Pool(6) as pool:
            for c, e in pool.imap_unordered(work, [data[i:i + 500] for i in range(0, len(data), 500)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v) < len(exs[k]): exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, ''.join('(%d,%d,%d)' % c for c in v))
    print('exit=0')
