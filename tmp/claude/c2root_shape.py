"""T2C2RootRel4 (V3CanonBump.lean) at C2 frames (t = 2, q = P_0 x != r, CL_M(r) not ending in q, upg(x-1) = some k):
n = 2, 3: is o_N(d) = o_M(d) for all d in CL_M(r)?  Is q-1 in subT(c0)?  c0 adjacent to q?"""
import sys, json, collections
R = '/home/koteitan/proofs/trio'
for p in [R+'/tmp/claude', R+'/tools', R+'/tmp/wf/WfDrE', R+'/tmp/wf/WfInvD']: sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, sumN, spa
import trio
from pv2 import load
def anc0(C, a, i):
    while i is not None and i > a: i = C.e.par(0, i)
    return i == a
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter()
    if not M < SRO: return cnt
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt
    C = Ctx(M)
    if not C.ok: return cnt
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt
    clM = C.CL(r)
    if (clM and clM[-1] == q) or C.upg(x - 1) is None: return cnt
    if not clM: cnt['CL empty'] += 1; return cnt
    c0 = clM[-1]
    sib = [w for w in C.ch(r) if c0 < w < q]
    inC0 = anc0(C, c0, q - 1)
    for n in (2, 3):
        N = trio.expand(M, n); CN = Ctx(N)
        if not CN.ok: continue
        cnt['frames'] += 1
        same = all(CN.o(d) == C.o(d) for d in clM)
        cnt['all same=%s q-1 in subT(c0)=%s adj=%s' % (same, inC0, not sib)] += 1
        sN = spa(C.v(r), sumN([CN.o(d) for d in clM])); sM = spa(C.v(r), sumN([C.o(d) for d in clM]))
        cnt['spArg equal=%s' % (sN == sM)] += 1
    return cnt
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter()
    with Pool(2) as pool:
        for f in sets:
            for c in pool.imap_unordered(measure, load(f), chunksize=200): tot.update(c)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
