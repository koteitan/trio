"""Does the rightmost path of tA (as in DiagAt/SuccAt: rest -> arg (nonzero, not succ) -> sub (arg zero, sub nonzero not succ))
pass through o(x) (x = last column)?  Per lastTy. Also: where does the path stop (diag / succ / other)? (2026-11-14)"""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, sumN
import ytosk_eval as Y
from pv2 import load
ONE = (Z, Z, Z)
def isSucc(t):
    while t != Z and t[2] != Z: t = t[2]
    return t == ONE
def walk(t):
    out = []
    while t != Z:
        if t[2] != Z: t = t[2]; continue
        out.append(t)
        a, b, _ = t
        if b != Z:
            if isSucc(b): return out, 'succ-arg'
            t = b; continue
        if a != Z and not isSucc(a): t = a; continue
        return out, 'end'
    return out, 'zero'
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x] == (0, 0, 0): return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    t = 2 if M[x][2] else (1 if M[x][1] else 0)
    roots = [i for i in range(len(M)) if M[i] == (0, 0, 0)]
    tA = sumN([C.o(i) for i in roots])
    path, stop = walk(tA)
    ox = C.o(x)
    hit = ox in path
    cnt['t%d hits o(x)=%s' % (t, hit)] += 1
    cnt['t%d stop=%s' % (t, stop)] += 1
    if not hit:
        k = 't%d' % t
        if k not in ex or len(M) < len(ex[k][0]):
            ex[k] = (''.join('(%d,%d,%d)' % c for c in M), Y.tstr(tA), Y.tstr(ox), C.e.par(0, x), C.counted(C.e.par(0, x), x) if C.e.par(0, x) is not None else None)
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(3) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v[0]) < len(exs[k][0]): exs[k] = v
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in exs.items(): print('EX', k, v)
