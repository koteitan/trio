"""SibColU3 pairs in N = M[n] (t = 2 frames, n = 2, 3), classified by position relative to the copies (2026-11-14):
 (a) both >= r + L (copies of P = M[n-1] columns), (b) both < r + L, (c) mixed.
 For (a): is (u - L, w - L) an adjacent same-column sibling pair of P with the same guard le1(P, r, .)?"""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tools', '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD', '/home/koteitan/proofs/trio/tmp/claude']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
import trio
from probe_t2vrak import le1 as le1C
from pv2 import load
def pairs(C, M):
    for p in range(len(M)):
        ch = C.ch(p)
        for u, w in zip(ch, ch[1:]):
            if M[u] != M[w] or M[u] == C.e.bump(p): continue
            if C.counted(p, u) and C.counted(p, w): continue
            bb = C.e.bump(w)
            jw = [j for j in C.ch(w) if M[j] == bb]
            if not jw or all(not C.ch(j) for j in jw): continue
            yield p, u, w
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter()
    if not M < SRO: return cnt
    x = len(M) - 1
    if x < 1: return cnt
    t = 2 if M[x][2] != 0 else (1 if M[x][1] != 0 else 0)
    if t == 0 and M[x] == (0, 0, 0): return cnt
    C = Ctx(M)
    if not C.ok: return cnt
    r = C.e.par(t, x)
    if r is None: return cnt
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        pp = set((u, w) for _, u, w in pairs(CP, P))
        for p, u, w in pairs(CN, N):
            if u >= r + L:
                cl = 'a'
                ok = (u - L, w - L) in pp
                cnt['t%d a: pair in P=%s' % (t, ok)] += 1
                cnt['t%d a: guard same=%s' % (t, le1C(CP, r, u - L) == le1C(CP, r, w - L))] += 1
            elif w < r + L:
                cl = 'b'
                cnt['t%d b: pair also in P=%s' % (t, (u, w) in pp)] += 1
                cnt['t%d b: vN=vP both=%s' % (t, CN.v(u) == CP.v(u) and CN.v(w) == CP.v(w))] += 1
            else:
                cl = 'c'
                cnt['c: u=%s w-copyroot=%s' % ('r' if u == r else ('<r' if u < r else '>=r'), w - r - L)] += 1
            cnt['t%d %s' % (t, cl)] += 1
    return cnt
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter()
    with Pool(3) as pool:
        for f in sets:
            for c in pool.imap_unordered(measure, load(f), chunksize=200): tot.update(c)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
