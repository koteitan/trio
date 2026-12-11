"""c1-lev-t (2026-12-11): drop of the last column x: at the frames (k, c) with c a strict row-0 ancestor of x, c counted in M and in T:
does a rewrite in M imply a rewrite in T?  (B = state before c, the same in M and T.)  Classified by the type of x.
usage: nice -n 15 python3 probe_droprw.py SET.(pkl|json) [procs] [stride]"""
import sys, pickle, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
from probe_inv3_prefix import Ctx, Z, lt, le
from multiprocessing import Pool
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    x = len(M) - 1
    if x < 1: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    t = 0 if M[x][1] == 0 else (1 if M[x][2] == 0 else 2)
    c = C.e.par(0, x)
    while c is not None:
        k = C.e.par(0, c)
        if k is None: break
        clM = C.CL(k); clT = CT.CL(k)
        if c in clM and c in clT:
            B = C.pre(k, clM[:clM.index(c)]); BT = CT.pre(k, clT[:clT.index(c)])
            sM, yM, _ = C.o(c); sT, yT, _ = CT.o(c)
            rM = lt(B, yM) and lt((C.v(k), Z, Z), (sM, yM, Z))
            rT = lt(BT, yT) and lt((CT.v(k), Z, Z), (sT, yT, Z))
            key = 't=%d: same B %s, rewrite M %s, rewrite T %s' % (t, B == BT, rM, rT)
            cnt[key] += 1; keep(ex, key, (len(M), ms(M), k, c))
        c = k
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items(): keep(exs, kk, v)
    return tot, exs
if __name__ == '__main__':
    f = sys.argv[1]
    data = json.load(open(f)) if f.endswith('.json') else pickle.load(open(f, 'rb'))
    if len(sys.argv) > 3: data = data[::int(sys.argv[3])]
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 100] for i in range(0, len(data), 100)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()):
        if 'M True, rewrite T False' in kk or 'same B False' in kk: print('EX', kk, v)
