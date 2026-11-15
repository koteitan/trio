"""Collect the open instances of QRNoSwitchD from the sets: last column x with row 2 = 1, P_0(x) = P_2(x) = r,
no column upgrades to x, upg(x - 1) != none, CL M r = L' ++ [c, x], B' = spArg(v(r), 0, sum o(L')) != 0, and the
trigger at c in M (B' < y and Omega_{v(r)} < o(c)).  Output: qrd_<set>.json = list of [matrix, r, c].
usage: collect_qrd.py <set name> ...   (names as in tmp/codex/inv3v3_inputs_sets_20261101.json)"""
import sys, json, collections, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, sumN, spa
import ytosk_eval2 as Y2
from pv2 import load
def measure(m):
    M = list(map(tuple, m))
    x = len(M) - 1
    if x < 3 or M[x][2] != 1 or not M < SRO: return None
    e = Y2.Ev2(M)
    r = e.par(2, x)
    if r is None or e.par(0, x) != r: return None
    if e._upg[x - 1] is None: return None
    if any(e._upg[i] == x for i in range(x)): return None
    C = Ctx(M)
    if not C.ok: return None
    cl = C.CL(r)
    if len(cl) < 2 or cl[-1] != x: return ('cl', None)
    c = cl[-2]; oM = C.o(c); a = C.v(r)
    Bp = spa(a, sumN([C.o(d) for d in cl[:-2]]))
    if Bp == Z: return ('B0', None)
    if not (lt(Bp, oM[1]) and lt((a, Z, Z), (oM[0], oM[1], Z))): return ('notrig', None)
    return ('open', [[list(t) for t in M], r, c])
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    with Pool(2) as pool:
        for f in sets:
            name = f.split('/')[-1].replace('.pkl', '')
            cnt = collections.Counter(); out = []; seen = set()
            for res in pool.imap_unordered(measure, load(f), chunksize=500):
                if res is None: continue
                cnt[res[0]] += 1
                if res[0] == 'open':
                    k = json.dumps(res[1][0])
                    if k not in seen: seen.add(k); out.append(res[1])
            print(name, dict(cnt), 'distinct open', len(out), flush=True)
            if out: json.dump(out, open('qrd_%s.json' % name, 'w'))
