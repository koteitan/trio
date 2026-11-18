"""c1-last-dom: the children of a topped c0 in T = M.take x, C1 (2026-11-19), for the shape fact C1TopNoKid.
Per topped c0: the kinds of its children in T ('bump' = column bump(c0), 'unc' = not counted and not bump, 'cnt'),
the kinds of the children of q in M before x, and whether col c0 = col q.
usage: nice -n 15 python3 probe_c0kids.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def kinds(C, i, ds):
    out = []
    for d in ds:
        if C.M[d] == C.e.bump(i): out.append('bump')
        elif C.counted(i, d): out.append('cnt')
        else: out.append('unc')
    return out
def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SROT: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if clM and clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    clT = CT.CL(r)
    if not clT: return cnt, ex
    c0 = clT[-1]
    if not CT.e.topped(c0): return cnt, ex
    kc = kinds(CT, c0, CT.ch(c0)); kq = kinds(C, q, [d for d in C.ch(q) if d < x])
    key = 'c0 kids %s | q kids before x %s | col c0 = col q: %s' % (' '.join(sorted(set(kc))), ' '.join(sorted(set(kq))) or '-', M[c0] == M[q])
    cnt[key] += 1; keep(ex, key, (len(M), ms(M), r, q, c0))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items(): keep(exs, kk, v)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
