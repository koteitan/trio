"""Step behaviour of the rightmost-path end type along the root path Rt -> x (2026-11-14).
Ty(t) in {succ, end, zero} by the walk of DiagAt/SuccAt. For each c on the path with next node e (P_0 e = c):
compare Ty(o(c)) with Ty(o(e)); classify: e counted in c / last counted child / trigger at e's step / e bump child."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, sumN, spa
from pv2 import load
from rightpath import walk
def ty(t): return walk(t)[1]
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter()
    if not M < SRO: return cnt
    x = len(M) - 1
    if x < 1 or M[x] == (0, 0, 0): return cnt
    C = Ctx(M)
    if not C.ok: return cnt
    t = 2 if M[x][2] else (1 if M[x][1] else 0)
    path = []; i = x
    while i is not None: path.append(i); i = C.e.par(0, i)
    path = path[::-1]  # Rt ... x
    for c, e in zip(path, path[1:]):
        tc, te = ty(C.o(c)), ty(C.o(e))
        cl = C.CL(c)
        kind = 'bumpchild' if M[e] == C.e.bump(c) else ('uncounted' if e not in cl else ('last' if cl[-1] == e else 'notlast'))
        trig = ''
        if kind == 'last':
            idx = cl.index(e); B = C.pre(c, cl[:idx]); s, y, _ = C.o(e)
            trig = ' trig' if (lt(B, y) and lt((C.v(c), Z, Z), (s, y, Z))) else ' notrig'
        if kind in ('bumpchild', 'uncounted'):
            argc = C.o(c)[1]
            cnt['t%d %s arg(c)=0:%s e last child:%s' % (t, kind, argc == Z, C.ch(c)[-1] == e)] += 1
        if kind == 'last' and trig == ' trig':
            s_, y_, _ = C.o(e)
            import ytosk_eval as YY
            hi = YY.cut(YY.add(s_, (Z, Z, Z)), y_)
            cnt['t%d trig lowpart nonzero:%s' % (t, hi != y_)] += 1
        same = tc == te
        key = 't%d %s%s %s->%s' % (t, kind, trig, te, tc) if not same else 't%d %s%s same' % (t, kind, trig)
        if e == x: key = 'atX ' + key
        cnt[key] += 1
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
    for k, v in sorted(tot.items()): print(v, k)
