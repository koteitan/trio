"""Monotonicity of the values from T = M.take x to N = M[n] at t = 0 (2026-11-15, agent T0).
M below SRO, x = last column (a,0,0), r = P_0(x), N = M[n], n = 2, 3.  For every column e < r:
  o_T(e) <= o_N(e)   and   v_T(e) <= v_N(e)
(the columns whose value does not depend on x have o_T = o_M = o_N).  Also for r <= e < x.
usage: CAP=3000 nice -n 15 python3 omono.py NPROC OUT.log set1.pkl ..."""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds')
from common import *
from pv2 import load
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        k2 = '%s=%s' % (key, ok); cnt[k2] += 1
        if (not ok) and (k2 not in ex or len(M) < ex[k2][0]): ex[k2] = (len(M), mstr(M), str(info)[:300])
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 2 or M[x][1] != 0 or M[x][2] != 0 or M[x] == (0, 0, 0): return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(0, x)
    if r is None: return cnt, ex
    T = Ctx(M[:x])
    if not T.ok: return cnt, ex
    cnt['t0 steps'] += 1
    for n in (2, 3):
        CN = Ctx(expand(M, n))
        if not CN.ok: cnt['N eval fails'] += 1; continue
        for e in range(x):
            if T.o(e) == C.o(e) == CN.o(e) and T.v(e) == C.v(e) == CN.v(e): continue
            where = 'e < r' if e < r else 'r <= e < x'
            if T.o(e) != CN.o(e) or C.o(e) != CN.o(e): note('o_T <= o_N (%s, o changes)' % where, le(T.o(e), CN.o(e)), (n, e))
            if T.v(e) != CN.v(e) or C.v(e) != CN.v(e): note('v_T <= v_N (%s, v changes)' % where, le(T.v(e), CN.v(e)), (n, e))
            if e < r:
                note('o_N <= o_M (e < r)', le(CN.o(e), C.o(e)), (n, e))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    nproc = int(sys.argv[1]); outf = sys.argv[2]
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[3:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    done = set()
    if os.path.exists(outf):
        for line in open(outf):
            try: done.add(json.loads(line)['set'])
            except Exception: pass
    with Pool(nproc) as pool:
        for f in sets:
            nm = f.split('/')[-1]
            if nm in done or os.path.getsize(f) == 0: continue
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            tot = collections.Counter(); exs = {}
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            with open(outf, 'a') as fo:
                fo.write(json.dumps({'set': nm, 'matrices': len(data), 'cap': CAP, 'counts': dict(tot), 'examples': exs}) + '\n')
