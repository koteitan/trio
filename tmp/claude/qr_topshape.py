"""Top shape preservation along the path x-1 -> c at QRNoSwitchD frames (2026-11-14).
TopShape(t) = (head subscript, arg != 0, more than one summand). For each path column at depth k above x-1
(k = 0 is x-1), compare TopShape of o and v in M and T; also the argument of o."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, sumN, spa
from pv2 import load
def top(t):
    if t == Z: return ('z',)
    return (t[0], t[1] != Z, t[2] != Z)
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None or C.e.par(0, x) != r: return cnt, ex
    if any(C.upg(i) == x for i in range(x)): return cnt, ex
    cl = C.CL(r)
    if not cl or len(cl) < 3 or cl[-1] != x: return cnt, ex
    c = cl[-2]; oM = C.o(c); a = C.v(r)
    Bp = spa(a, sumN([C.o(dd) for dd in cl[:-2]]))
    if Bp == Z or not (lt(Bp, oM[1]) and lt((a, Z, Z), (oM[0], oM[1], Z))): return cnt, ex
    if C.upg(x - 1) is None: return cnt, ex
    T = Ctx(M[:-1])
    if not T.ok: return cnt, ex
    path = []; i = x - 1
    while i is not None and i != c: path.append(i); i = C.e.par(0, i)
    path.append(c)
    cnt['cases'] += 1
    allok = True
    for k, i in enumerate(path):
        kk = min(k, 3)
        for tag, f, g in (('v', C.v, T.v), ('o', C.o, T.o), ('arg', lambda j: C.o(j)[1], lambda j: T.o(j)[1])):
            same = top(f(i)) == top(g(i))
            cnt['depth%d %s top same=%s' % (kk, tag, same)] += 1
            if k >= 1 and not same: allok = False
    cnt['all above leaf same=%s' % allok] += 1
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(3) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200): tot.update(c)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
