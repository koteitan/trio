"""C2Kids6 field 1, upgrade case (upg M (c0-1) = c0), on the distinct C2 frames (c2_frames.json).
Classify: is Lc0 empty, does v(c0) change in N = M[n], where is q-1 relative to c0, the shape of c0."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv3_prefix import Ctx, Z, lt, le
import trio
import ytosk_eval as Y
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def anc0(C, a, i):
    while i is not None and i > a: i = C.e.par(0, i)
    return i == a
rows = json.load(open('c2_frames.json'))
cnt = collections.Counter(); ex = {}
def note(k, M, info=None):
    cnt[k] += 1
    if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
for row in rows:
    M = [tuple(c) for c in row['M']]; x, r, q = row['x'], row['r'], row['q']
    C = Ctx(M)
    if not C.ok: cnt['unresolved'] += 1; continue
    cl = C.CL(r)
    if not cl: cnt['CL empty'] += 1; continue
    c0 = cl[-1]; Lc0 = cl[:-1]
    w = q - 1
    len1 = (C.e.par(0, w) == c0 and C.ch(w) == [] and C.upg(w) == q and C.CL(c0) and C.CL(c0)[-1] == w)
    up = C.upg(c0 - 1) == c0
    cnt['frames'] += 1
    cnt['upg(c0-1)=c0: %s, C2Len1: %s' % (up, bool(len1))] += 1
    if not up or len1: continue
    note('UP', M, (r, q, c0))
    note('UP len(Lc0)=%d' % min(len(Lc0), 3), M, (r, q, c0))
    chr_ = C.ch(r)
    between = [d for d in chr_ if c0 < d < q]
    note('UP #children of r between c0 and q = %d' % len(between), M, (r, q, c0))
    note('UP q-1 in subT(c0)=%s' % anc0(C, c0, q - 1), M, (r, q, c0))
    note('UP upg(q-1)=q: %s' % (C.upg(q - 1) == q), M, (r, q, c0))
    note('UP e2(c0)=%d' % M[c0][2], M, (r, q, c0))
    bj = [j for j in C.ch(c0) if M[j] == C.e.bump(c0)]
    note('UP #bump children of c0=%d' % len(bj), M, (r, q, c0))
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N unresolved'] += 1; continue
        note('UP n vN(c0)=vM(c0): %s' % (CN.v(c0) == C.v(c0)), M, (n, r, q, c0))
        note('UP n vN(c0-1)=vM(c0-1): %s' % (CN.v(c0 - 1) == C.v(c0 - 1)), M, (n, r, q, c0))
        note('UP n oN(c0)=oM(c0): %s' % (CN.o(c0) == C.o(c0)), M, (n, r, q, c0))
        ok = all(CN.o(d) == C.o(d) for d in Lc0)
        note('UP n field1: %s' % ok, M, (n, r, q, c0))
        chg = [(k, i) for i in range(q) for k in 'ov' if (CN.o(i) if k == 'o' else CN.v(i)) != (C.o(i) if k == 'o' else C.v(i))]
        note('UP n changed calls before q: min col >= c0: %s' % (all(i >= c0 for _, i in chg)), M, (n, r, q, c0, chg[:6]))
        note('UP n any changed call before q: %s' % bool(chg), M, (n, r, q, c0, chg[:6]))
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()): print('EX', k, v)
