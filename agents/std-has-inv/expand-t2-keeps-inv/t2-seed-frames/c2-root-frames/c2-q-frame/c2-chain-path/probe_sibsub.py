"""c2-chain-path (2026-12-11): sibling subtrees as column sequences.
(1) SibSubDec: for consecutive children a < b of a column p, seq(b) <= seq(a), where seq(i) = the columns i .. end of
    the row-0 subtree of i, compared lexicographically column by column (columns by colLe; a proper prefix is less).
    Split by: seq(b) < seq(a), seq(b) = seq(a), seq(b) > seq(a) (a failure).
(2) At consecutive counted children d < b of a column a with the premise of hiSame (CL(b) nonempty, the last summand
    of arg o(b) at least Omega_{v(b)+1}) and a child of a after b: is seq(b) = seq(d)?
usage: nice -n 15 python3 probe_sibsub.py SET.pkl [procs] [stride]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, succ
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def last_summand(t):
    while t[2]: t = t[2]
    return (t[0], t[1], Z)
def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SROT: return cnt, ex
    n = len(M)
    def sub_end(j):
        e = j + 1
        while e < n and M[e][0] > M[j][0]: e += 1
        return e
    def seq(i): return M[i:sub_end(i)]
    C = None
    try:
        C = Ctx(M)
        if not C.ok: C = None
    except Exception:
        C = None
    ch = [[] for _ in range(n)]
    for i in range(1, n):
        j = i - 1
        while j >= 0 and M[j][0] >= M[i][0]: j -= 1
        if j >= 0: ch[j].append(i)
    for p in range(n):
        for a, b in zip(ch[p], ch[p][1:]):
            sa, sb = seq(a), seq(b)
            k = 'SibSubDec: seq(b) %s seq(a)' % ('<' if sb < sa else ('=' if sb == sa else '> (FAIL)'))
            cnt[k] += 1; keep(ex, k, (n, ms(M), p, a, b))
    if C is None: return cnt, ex
    for a in range(n):
        cl = C.CL(a)
        if len(cl) < 2: continue
        b = cl[-1]; d = cl[-2]
        if not C.CL(b): continue
        sb_, yb, _ = C.o(b)
        if not yb: continue
        if lt(last_summand(yb), (succ(C.v(b)), Z, Z)): continue
        if not any(c > b for c in C.ch(a)): continue
        k = 'high, a child after b: seq(b) = seq(d) %s; v(d) = v(b) %s; consecutive children %s' % (
            seq(b) == seq(d), C.v(d) == C.v(b), not any(d < c < b for c in C.ch(a)))
        cnt[k] += 1; keep(ex, k, (n, ms(M), a, d, b))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); best = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for k, v in e.items(): keep(best, k, v)
    return tot, best
if __name__ == '__main__':
    f = sys.argv[1]; data = pickle.load(open(f, 'rb'))
    if isinstance(data, dict): data = list(data.values()) if not isinstance(next(iter(data)), tuple) else list(data.keys())
    stride = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    data = data[::stride]
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 200] for i in range(0, len(data), 200)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('set', f.split('/')[-1], 'stride', stride, 'matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
