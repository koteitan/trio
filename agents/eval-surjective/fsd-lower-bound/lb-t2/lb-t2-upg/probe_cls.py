"""lb-t2-upg probe 1 (2026-11-15): the class of x for t = 2 and the details of the class upg.
A below SRO, x last column with e2 = 1, q = P_0(x), r = P_2(x).
Classes as in tmp/claude/t2base.py: bump (col x = bump q) first, then upg (upg(x-1) = x), otherwise cnt.
Printed: counts of the class, of structural flags, and the smallest examples with the values."""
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
from depbranch import deps
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def ts(t):
    return Y.show(t) if hasattr(Y, 'show') else str(t)
NS = (2, 3, 4)
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok=True, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None: return cnt, ex
    xb = M[x] == CA.e.bump(q)
    xu = CA.upg(x - 1) == x
    cls = 'bump' if xb else ('upg' if xu else 'cnt')
    cnt['class %s' % cls] += 1
    cnt['flags bump=%s upg=%s' % (xb, xu)] += 1
    xcnt = CA.counted(q, x)
    cnt['%s: x counted at q in A = %s' % (cls, xcnt)] += 1
    if cls != 'upg': return cnt, ex
    r = CA.e.par(2, x); m1 = CA.e.par(1, x)
    note('upg: q == x-1', q == x - 1)
    note('upg: r == P1(x)', r == m1)
    note('upg: P1(x-1) == P1(x)', CA.e.par(1, x - 1) == m1)
    note('upg: P0(x-1) == q', CA.e.par(0, x - 1) == q)
    note('upg: q is anc of x-1', True, None)
    note('upg: e2(x-1)', M[x - 1][2])
    note('upg: v_A(x) == v(P1 x) + w', CA.v(x) == Y.sf(Y.add(CA.v(m1) if m1 is not None else Z, Y.omega((Z, Z, Z)))))
    for n in NS:
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: note('N not ok'); continue
        eta = natT(n - 2)
        note('upg n=%d: N[x] == (a,b,0)' % n, N[x] == (M[x][0], M[x][1], 0))
        note('upg n=%d: upg_N(x-1) = %s' % (n, 'none' if CN.upg(x - 1) is None else ('x' if CN.upg(x - 1) == x else 'other')))
        note('upg n=%d: x counted at q in N = %s' % (n, CN.counted(q, x)))
        note('upg n=%d: ch_N(q) == ch_A(q)' % n, CN.ch(q) == CA.ch(q))
        val = lambda C, c: C.o(c[1]) if c[0] == 'o' else C.v(c[1])
        for call in (('v', x - 1), ('o', x - 1), ('o', q), ('v', q)):
            old, new = val(CA, call), val(CN, call)
            rel = '%s,%s' % (call[0], 'x-1' if call[1] == x - 1 else 'q')
            if call[1] == q and q == x - 1 : rel += '(q=x-1)'
            note('upg n=%d (%s) changed' % (n, rel), old != new)
            if old != new:
                note('upg n=%d (%s) LB' % (n, rel), PL.le(PL.fsD(old, eta), new), (n, call))
                note('upg n=%d (%s) LBstrict' % (n, rel), lt(PL.fsD(old, eta), new), (n, call))
                note('upg n=%d (%s) UB' % (n, rel), lt(new, old), (n, call))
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
    for k, v in sorted(exs.items()): print('EX', k, v)
