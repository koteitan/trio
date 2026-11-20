"""c2-chain-path (2026-11-20): is SibSingleW a general property?  For every column w with a bump child b that has a child c with
row 1 >= row 1 of w (the premise of BumpLeaf): is b the only child of w?
usage: nice -n 15 python3 probe_bumponly.py FAMILY.pkl [...]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']: sys.path.insert(0, p)
from probe_inv3_prefix import Ctx
from multiprocessing import Pool
def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        M = [tuple(c) for c in M]; C = Ctx(M)
        if not C.ok: continue
        for w in range(len(M)):
            for b in C.ch(w):
                if M[b] != C.e.bump(w): continue
                if not any(M[c][1] >= M[w][1] for c in C.ch(b)): continue
                k = 'bump child b of w with a child of row 1 >= e1(w): b the only child of w %s' % (C.ch(w) == [b])
                cnt[k] += 1
                if C.ch(w) != [b] and (k not in ex or len(M) < len(ex[k])): ex[k] = M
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
