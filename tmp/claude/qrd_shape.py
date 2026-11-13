"""QRNoSwitchD cases (QRNoSwitchC with upg_M(x-1) = some u): where is x-1 under c, where is u, m = P_1(x-1),
the chain from x-1 up to c (counted at each step?), and is c's argument y' decided like y."""
import sys, json, collections, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, sumN, spa
import ytosk_eval as Y
from pv2 import load
def anc(C, i):
    out = []
    while i is not None:
        out.append(i); i = C.e.par(0, i)
    return out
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
    if not cl or len(cl) < 2 or cl[-1] != x: return cnt, ex
    c = cl[-2]; oM = C.o(c); a = C.v(r); Lp = cl[:-2]
    Bp = spa(a, sumN([C.o(d) for d in Lp]))
    if Bp == Z or not (lt(Bp, oM[1]) and lt((a, Z, Z), (oM[0], oM[1], Z))): return cnt, ex
    u = C.upg(x - 1)
    if u is None: return cnt, ex
    T = Ctx(M[:-1])
    if not T.ok: return cnt, ex
    cnt['cases'] += 1
    path = anc(C, x - 1)  # x-1, parent, ..., root
    if c not in path: cnt['x-1 not under c'] += 1; return cnt, ex
    depth = path.index(c)
    cnt['depth(x-1 below c)=%d' % min(depth, 4)] += 1
    mm = C.e.par(1, x - 1)
    cnt['u=%s' % ('c' if u == c else ('r' if u == r else ('on path' if u in path else 'other')))] += 1
    cnt['m=P1(x-1)=%s' % ('c' if mm == c else ('r' if mm == r else ('on path' if mm in path else 'other')))] += 1
    cnt['e2(x-1)=%d' % M[x - 1][2]] += 1
    chain = path[:depth + 1]
    cnt['chain counted=%s' % all(C.counted(chain[i + 1], chain[i]) for i in range(depth))] += 1
    cnt['x-1 last child of parent=%s' % (C.ch(path[1])[-1] == x - 1)] += 1
    k = 'd%d_u%s' % (min(depth, 4), 'c' if u == c else 'x')
    if k not in ex or len(M) < len(ex[k][0]):
        ex[k] = (''.join('(%d,%d,%d)' % t for t in M), r, c, u, mm, Y.tstr(oM[1]), Y.tstr(T.o(c)[1]), Y.tstr(Bp))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names: sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v[0]) < len(exs[k][0]): exs[k] = v
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in sorted(exs.items()): print('EX', k, v)
