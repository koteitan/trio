"""copy-levels: how the levels of a copy column arise.  t = 2 matrices below SRO, n = 2, 3, N = M[n], P = M[n-1],
V = v_P(r), V' = v_N(r+L), q = P_0(x).  Path levels as PathLvAll (frames() of vracopy.py).
  rootN : the path levels of the copy root r + L in N (they are path levels of every copy column whose path reaches
          r + L).  Each is classified: 'P-level of r' (a path level of r in P or V), 'V' (= v_P(r)), else 'other'
          with its relation to V.
  rN_in_P : every path level of r in N is a path level of r in P               (levels above r, N against P)
  rP_in_N : the converse
  case   : the configuration of the seed (qr: q = r, x not an upgrade target; sv: q = r, x - 1 upgrades to x;
           qn: q != r last counted child of r; C: otherwise)
Usage: CAP=600 NP=2 nice -n 15 python3 probe_lev.py SET.pkl ..."""
import sys, json, collections, os, random
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
from vracopy import frames
import trio, ytosk_eval as Y
from pv2 import load
T = Y.tstr


def measure(matrix):
    M = list(matrix); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None: return cnt, ex
    L = x - r
    clM = C.CL(r)
    if q == r: case = 'sv' if C.upg(x - 1) == x else 'qr'
    else: case = 'qn' if (clM and clM[-1] == q) else 'C'
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        fN, pN = frames(CN); fP, pP = frames(CP)
        V = CP.v(r)
        cnt['%s pairs (M, n)' % case] += 1
        if not pN[r] <= pP[r]:
            cnt['%s rN_in_P.fail' % case] += 1
            if 'rN_in_P' not in ex or len(M) < len(ex['rN_in_P']['matrix']):
                ex['rN_in_P'] = dict(matrix=M, n=n, N=[T(u) for u in pN[r]], P=[T(u) for u in pP[r]])
        if not pP[r] <= pN[r]: cnt['%s rP_in_N.fail' % case] += 1
        UPr = pP[r] | {V}
        for u in pN[r + L]:
            if u == V: k = 'V'
            elif u in UPr: k = 'P-level of r'
            else:
                k = 'other ' + ('<V' if lt(u, V) else '>V')
                key = '%s rootN %s' % (case, k)
                if key not in ex or len(M) < len(ex[key]['matrix']):
                    ex[key] = dict(matrix=M, n=n, u=T(u), V=T(V), V2=T(CN.v(r + L)), vq=T(CN.v(q)))
            cnt['%s rootN %s' % (case, k)] += 1
    return cnt, ex


if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '0'))
    sets = [f for f in json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
            if f.split('/')[-1] in sys.argv[1:]]
    tot = collections.Counter(); exs = {}
    with Pool(int(os.environ.get('NP', '2'))) as pool:
        for f in sets:
            data = [m for m in load(f) if len(m) > 1 and m[-1][2] != 0]
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v['matrix']) < len(exs[k]['matrix']): exs[k] = v
    print('FINAL')
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str)[:700])
