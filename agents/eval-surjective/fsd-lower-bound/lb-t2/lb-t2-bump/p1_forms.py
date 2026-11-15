"""lb-t2-bump probe 1 (2026-11-15): the classes of x and the explicit forms at the bases of the class bump.
A < SRO, x last column with e2 = 1, q = P_0(x), N = A[n] (n = 2, 3).
Class: bump if col x = bump q; else upg if upg(x-1) = x; else cnt.
Prints the smallest examples of the class bump with the values at (v,q), (o,q) in A and N.
usage: CAP=6000 nice -n 15 python3 p1_forms.py std_a.pkl ..."""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
import probe as PL
import trio
import ytosk_eval as Y
from pv2 import load
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None: cnt['no q'] += 1; return cnt, ex
    xb = M[x] == CA.e.bump(q)
    xu = CA.upg(x - 1) == x
    isupg = x in CA.e.upgs
    cnt['xb=%s xu=%s isUpg(x)=%s' % (xb, xu, isupg)] += 1
    if not xb: return cnt, ex
    r = CA.e.par(2, x)
    cnt['bump: e2(q)=%d' % M[q][2]] += 1
    cnt['bump: q<r=%s q==r=%s' % (q < r, q == r)] += 1
    cnt['bump: x-1==q %s' % (x - 1 == q)] += 1
    nb = sum(1 for j in CA.ch(q) if M[j] == CA.e.bump(q))
    cnt['bump: #bump kids of q = %d, #kids = %d' % (min(nb, 3), min(len(CA.ch(q)), 3))] += 1
    key = 'e2q=%d kids=%d' % (M[q][2], min(len(CA.ch(q)), 3))
    info = []
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N not ok'] += 1; continue
        info.append((n, mstr(N), Y.tstr(CA.v(q)), Y.tstr(CN.v(q)), Y.tstr(CA.o(q)), Y.tstr(CN.o(q)),
                     Y.tstr(PL.fsD(CA.v(q), natT(n - 2))), Y.tstr(PL.fsD(CA.o(q), natT(n - 2)))))
        cnt['bump: v(q) changed=%s' % (CA.v(q) != CN.v(q))] += 1
        cnt['bump: o(q) changed=%s' % (CA.o(q) != CN.o(q))] += 1
    ex[key] = (len(M), mstr(M), q, r, info)
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()):
        print('EX', k, v[0], v[1], 'q=%d r=%d' % (v[2], v[3]))
        for t in v[4]:
            print('   n=%d N=%s' % (t[0], t[1]))
            print('     vA(q)=%s' % t[2]); print('     vN(q)=%s' % t[3])
            print('     oA(q)=%s' % t[4]); print('     oN(q)=%s' % t[5])
            print('     fsD vA=%s' % t[6]); print('     fsD oA=%s' % t[7])
