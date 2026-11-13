"""DecPUntop cases (C1 frame, c0 = last counted child of r in T untopped): shape of c0 vs q.
bump terms of c0 (in T) and of q (children < x, in M), sibling count between, P_1, exponent strictness."""
import sys, json, collections, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, sumN
import ytosk_eval as Y
from pv2 import load
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if (clM and clM[-1] == q) or C.upg(x - 1) is not None: return cnt, ex
    T = Ctx(M[:-1])
    if not T.ok: return cnt, ex
    cl = T.CL(r)
    if not cl: return cnt, ex
    c0 = cl[-1]
    if T.e.topped(c0): return cnt, ex
    cnt['untop'] += 1
    sibs = [w for w in T.ch(r) if c0 < w < q]
    cnt['between=%d' % min(len(sibs), 3)] += 1
    cnt['colEq=%s' % (M[c0] == M[q])] += 1
    bq = [C.bumpTerm(q, d) for d in C.ch(q) if d < x]
    bc = [T.bumpTerm(c0, d) for d in T.ch(c0)]
    nq = sum(1 for t in bq if t != Z); nc = sum(1 for t in bc if t != Z)
    cnt['nbump c0=%d q=%d' % (min(nc, 3), min(nq, 3))] += 1
    cnt['P1c0=r:%s P1q=r:%s' % (T.e.par(1, c0) == r, C.e.par(1, q) == r)] += 1
    Eq = sumN([ONE] + bq); Ec = sumN([ONE] + bc)
    cnt['exp_q<exp_c0=%s' % lt(Eq, Ec)] += 1
    cnt['sib: vT(c0)==vM(c0)=%s' % (T.v(c0) == C.v(c0))] += 1
    cnt['sib: vM(q)<=vM(c0)=%s' % le(C.v(q), C.v(c0))] += 1
    qk = [d for d in C.ch(q) if d < x]
    if qk:
        cnt['R: qkids_leaf=%s' % all(not C.ch(d) for d in qk)] += 1
        cnt['R: qkids_allbump=%s' % all(M[d] == C.e.bump(q) for d in qk)] += 1
    else:
        cnt['A-or-nonadj: between=%d' % min(len(sibs), 3)] += 1
    # first bump term comparison
    bq1 = [t for t in bq if t != Z]; bc1 = [t for t in bc if t != Z]
    if bq1 and bc1:
        cnt['first: %s' % ('q<c0' if lt(bq1[0], bc1[0]) else ('eq' if bq1[0] == bc1[0] else 'q>c0'))] += 1
    k = 'nb%d_%d' % (min(nc, 3), min(nq, 3))
    if k not in ex or len(M) < len(ex[k][0]):
        ex[k] = (''.join('(%d,%d,%d)' % t for t in M), r, c0, q, [Y.tstr(t) for t in bc], [Y.tstr(t) for t in bq])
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
