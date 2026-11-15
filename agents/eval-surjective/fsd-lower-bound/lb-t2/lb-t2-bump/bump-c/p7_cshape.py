"""bump-c probe 3 (2026-11-15): shapes of the old chain in the sub-class C.
How far is q - 1 from r (depth of q - 1 below r), is q - 1 the last counted child of r, the number of chain calls.
usage: CAP=6000 ALL=1 nice -n 15 python3 p7_cshape.py"""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
from pv2 import load
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def tag(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None or M[x] != CA.e.bump(q): return cnt, ex
    r = CA.e.par(2, x)
    cl = CA.CL(r)
    if cl and cl[-1] == q: return cnt, ex
    cc = 'C1' if CA.upg(x - 1) is None else 'C2'
    d = 0; c = q - 1
    while c != r and c is not None:
        c = CA.e.par(0, c); d += 1
    tag('%s depth of q-1 below r = %d' % (cc, min(d, 6)))
    tag('%s q-1 is the last counted child of r = %s' % (cc, bool(cl) and cl[-1] == q - 1))
    T1 = Ctx(M[:-1])
    if T1.ok:
        nch = sum(1 for i in range(r + 1, x) for b in 'ov' if (CA.o(i) if b == 'o' else CA.v(i)) != (T1.o(i) if b == 'o' else T1.v(i)))
        tag('%s changed calls between r and x = %s' % (cc, nch if nch < 8 else '8+'))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0')); NP = int(os.environ.get('NP', '2'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    sets = [f for f in sets if os.path.getsize(f) < 100 * 1024 * 1024]
    tot = collections.Counter(); exs = {}
    with Pool(NP) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
