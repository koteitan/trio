"""c1-lev-t (2026-12-11): a route to C1X1ClM by Buchholz's Lemma 3.4 (`lhd_comps`).
Case C1, T = M.take x, V = v_M(r), o_M(r) = psi_V(Y), X1 = t2X1 = spArg(v_T(r), 0, sum of o_T over CL_T(r)).
If X1 = Y or X1 <|_0 Y (`Lhd z X1 Y`, decided exactly by tools/lhd_exact.py), then X1 is closed at every level u where
Y is closed; Y is closed at every path level of r in M when Y is high (path_arg in M: o_M(k) = psi_u(Y)).
Counted: the shape o_M(r) = psi_V(Y) (single summand, subscript V), Y = spArg(V, 0, sum of o_M over CL_M(r)),
CL_M(r) = CL_T(r), v_T(r) = V, X1 = Y / X1 <| Y / neither, Y high (every summand >= Omega_{V+1}), X1 high.
usage: nice -n 15 python3 probe_x1lhd.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, spa, sumN
import lhd_exact as LE
import ytosk_eval as Y
T = Y.tstr
SROT = [tuple(c) for c in SRO]
ONE = (Z, Z, Z)


def app(a, y):
    return y if not a else (a[0], a[1], app(a[2], y))


def summands(t):
    out = []
    while t:
        out.append((t[0], t[1], Z)); t = t[2]
    return out


def high(t, V):
    om = (app(V, ONE), Z, Z)
    return all(not lt(g, om) for g in summands(t))


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    if not M < SROT: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if clM and clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    cnt['C1 matrices'] += 1
    V = C.v(r); oM = C.o(r)
    shape = bool(oM) and oM[0] == V and oM[2] == Z
    cnt['o_M(r) = psi_V(Y): %s' % shape] += 1
    if not shape:
        ex.append(('shape', len(M), str(M), T(oM), T(V))); return cnt, ex
    Ym = oM[1]
    cnt['Y = spArg(V, 0, sum o_M(CL_M r)): %s' % (Ym == spa(V, sumN([C.o(d) for d in clM])))] += 1
    cnt['CL_M(r) = CL_T(r): %s' % (clM == CT.CL(r))] += 1
    cnt['v_T(r) = V: %s' % (CT.v(r) == V)] += 1
    X1 = spa(CT.v(r), sumN([CT.o(d) for d in CT.CL(r)]))
    if X1 == Ym: rel = 'X1 = Y'
    elif LE.lhd(X1, Ym): rel = 'X1 <| Y'
    else: rel = 'neither'
    cnt['relation: %s' % rel] += 1
    hy = high(Ym, V); hx = high(X1, V)
    cnt['Y high: %s' % hy] += 1
    cnt['X1 high: %s' % hx] += 1
    if rel == 'neither' or not hy:
        ex.append((rel, len(M), str(M), T(X1), T(Ym), T(V), hy))
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = []
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(c); exs.extend(e)
    for k, v in sorted(tot.items()): print(v, k)
    exs.sort(key=lambda e: (e[1], e[2]))
    for e in exs[:20]: print('EX', e)
