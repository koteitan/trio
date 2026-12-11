"""c2-chain-path (2026-12-11): hiSame and RootHiSame as facts about every standard matrix, not only at the links of the
C2 path.  For every column a whose counted children are pre' ++ [d, b] (b the last counted child, d the one before it)
with CL(b) nonempty: write the argument of o(b) as P + t with t its last summand.  If t >= Omega_{v(b)+1}
(= psi_{v(b)+1}(0)): is v(d) = v(b), and psi_{v(a)}(0) < psi_{v(d)}(arg o(d))?  Also counted: where v(d) > v(b) when t is
not high (to see that the hypothesis is used), and the same question with d any earlier counted child; the high cases
are also split by the shape of a (a = 0, rows 1 and 2 of a nonzero) and by whether d is an upgrade target.
usage: nice -n 15 python3 probe_hisame_std.py SET.pkl [procs] [stride]"""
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
    C = Ctx(M)
    if not C.ok: return cnt, ex
    cnt['matrices'] += 1
    for a in range(len(M)):
        cl = C.CL(a)
        if len(cl) < 2: continue
        b = cl[-1]; d = cl[-2]
        if not C.CL(b): continue
        sb, yb, _ = C.o(b)
        if not yb: continue
        t = last_summand(yb)
        high = not lt(t, (succ(C.v(b)), Z, Z))
        vd, vb = C.v(d), C.v(b)
        sd, yd, _ = C.o(d)
        if high:
            ok1 = vd == vb
            ok2 = lt((C.v(a), Z, Z), (vd, yd, Z))
            key = 'high t: v(d) = v(b) %s, psi_v(a)(0) < psi_v(d)(arg o(d)) %s, s_d = v(d) %s' % (ok1, ok2, sd == vd)
            cnt[key] += 1; keep(ex, key, (len(M), ms(M), a, d, b))
            ua = [j for j in range(len(M)) if C.upg(j) == d]
            key = 'high t by shape: a = 0 %s, row 1 of a > 0 %s, row 2 of a > 0 %s, d upgrade target %s: v(d) = v(b) %s' % (
                a == 0, M[a][1] > 0, M[a][2] > 0, bool(ua), ok1)
            cnt[key] += 1; keep(ex, key, (len(M), ms(M), a, d, b))
            for d2 in cl[:-2]:
                key = 'high t, earlier d2: v(d2) = v(b) %s' % (C.v(d2) == vb)
                cnt[key] += 1; keep(ex, key, (len(M), ms(M), a, d2, b))
        else:
            key = 't not high: v(d) vs v(b): %s' % ('=' if vd == vb else ('>' if lt(vb, vd) else '<'))
            cnt[key] += 1; keep(ex, key, (len(M), ms(M), a, d, b))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items(): keep(exs, kk, v)
    return tot, exs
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
