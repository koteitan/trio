"""HDiagBumpArgNe (2026-11-15): t = 1, r = P_1(x). Walk up the row-0 path from r. At each step child e -> parent p:
is arg(p) == arg(e)? At the first step where they differ, classify: e not the last counted child of p / no trigger at e / trigger with low part."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
import ytosk_eval as Y
from pv2 import load
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter()
    if not M < SRO: return cnt
    x = len(M) - 1
    if x < 1 or M[x][2] != 0 or M[x][1] == 0: return cnt
    C = Ctx(M)
    if not C.ok: return cnt
    r = C.e.par(1, x)
    if r is None or C.e.par(0, r) is None: return cnt
    e = r; p = C.e.par(0, r); depth = 1
    first = None
    while p is not None:
        if C.o(p)[1] != C.o(e)[1]:
            cl = C.CL(p)
            if e not in cl: first = 'e uncounted in p'
            elif cl[-1] != e: first = 'e not last counted'
            else:
                B = C.pre(p, cl[:-1]); s, y, _ = C.o(e)
                trig = lt(B, y) and lt((C.v(p), Z, Z), (s, y, Z))
                if not trig: first = 'no trigger'
                else:
                    hi = Y.cut(Y.add(s, (Z, Z, Z)), y)
                    first = 'trigger, low part' if hi != y else 'trigger, no low part (?)'
            break
        e = p; p = C.e.par(0, p); depth += 1
    cnt['first break at depth %d: %s' % (min(depth, 3), first)] += 1
    def sub_of(a, t):
        if t == a: return True
        if t == Z: return False
        return sub_of(a, t[0]) or sub_of(a, t[1]) or sub_of(a, t[2])
    Br = C.o(r)[1]
    q = C.e.par(0, r)
    while q is not None:
        cnt['anc p: Br subterm of arg(p)=%s' % sub_of(Br, C.o(q)[1])] += 1
        q = C.e.par(0, q)
    d = C.e.par(0, r)
    while d is not None:
        c = C.e.par(0, d)
        if c is not None and M[d] == C.e.bump(c):
            cl = C.CL(d)
            if cl:
                e = cl[-1]; B = C.pre(d, cl[:-1]); s, y, _ = C.o(e)
                trig = lt(B, y) and lt((C.v(d), Z, Z), (s, y, Z))
                cnt['bump anc d: trigger at last counted=%s v(e)<v(d)=%s' % (trig, lt(C.v(e), C.v(d)))] += 1
            else:
                cnt['bump anc d: no counted child'] += 1
        d = c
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
