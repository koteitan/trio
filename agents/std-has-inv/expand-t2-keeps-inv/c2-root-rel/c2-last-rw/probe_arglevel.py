"""Is the relation of the ARGUMENTS a general property?  For a step of type t = 2 (M below SRO, last column with
row 2 = 1) and N = M[2]: for every column i < x whose o changes while v(i) stays the same, with i not q and not the
seed column, compare the arguments y_N, y_M of o_N(i) = psi_s(y_N), o_M(i) = psi_s(y_M):
  psi-level:  LhdE (o_N i) (o_M i)        (what the engine below x proves)
  arg-level:  LhdE y_N y_M                (the form of T2C2RootRel4 / C2LastRw, one frame)
classified by whether i is an ancestor of x (then the change comes through the seed columns) or off the path to x
(then it comes through an upgrade, as for c0 in the case C2), and by whether the frame of the last counted child of i
rewrites in M and in N.
usage: CAP=4000 nice -n 15 python3 probe_arglevel.py set1.pkl [set2.pkl ...]   (file names of the 86 sets)"""
import sys, os, json, collections, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tmp/claude', R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfInvX', R + '/tmp/codex']:
    sys.path.insert(0, p)
import audit as A
import trio
from probe_inv3_prefix import Z, ONE, lt, le, spa, sumN, split, succ
from lhd_exact import lhd, lhdE
from pv2 import load
SRO = [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0)]
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def measure(m):
    M = [tuple(c) for c in m]; cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None: return cnt, ex
    seed = r if q == r else C.e.par(0, q)
    N = [tuple(c) for c in trio.expand([list(c) for c in M], 2)]; CN = A.ctx(N)
    if not CN.ok: return cnt, ex
    cnt['steps'] += 1
    for i in range(x):
        if i == q or i == seed: continue
        oM, oN = C.o(i), CN.o(i)
        if oM == oN or CN.v(i) != C.v(i): continue
        clM, clN = C.CL(i), CN.CL(i)
        if clM != clN or not clM: cnt['changed column with another CL'] += 1; continue
        a = C.v(i); c = clM[-1]
        B = spa(a, sumN([C.o(d) for d in clM[:-1]]))
        sM, yM, _ = C.o(c); sN, yN, _ = CN.o(c)
        tM = lt(B, yM) and lt((a, Z, Z), (sM, yM, Z)); tN = lt(B, yN) and lt((a, Z, Z), (sN, yN, Z))
        anc = i
        j = x
        while j is not None and j > i: j = C.e.par(0, j)
        off = 'off the path to x' if j != i else 'ancestor of x'
        key = '%s, last frame rewrites M %s N %s' % (off, tM, tN)
        cnt['changed columns (same v)'] += 1
        okp = lhdE(oN, oM); oka = lhdE(oN[1], oM[1])
        cnt['%s: psi-level %s, arg-level %s' % (key, okp, oka)] += 1
        if not oka:
            k = 'arg-level false: ' + key
            if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), i)
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '4000'))
    sets = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            data = [m for m in load(f) if len(m) >= 2 and m[-1][2] == 1]
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print('after', f.split('/')[-1], dict(steps=tot['steps'], changed=tot['changed columns (same v)']), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
