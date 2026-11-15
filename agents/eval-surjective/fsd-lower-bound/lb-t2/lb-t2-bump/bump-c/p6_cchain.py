"""bump-c probe 2 (2026-11-15): candidate relations along the old chain of the sub-class C.
A in class bump, sub-class C; tau = valuation of A.take x; V = v(r), s' = v_{A[2]}(q), sh = sh_{V, s'}, shf(t) = s' + sh(t - V).
C1: upg(x-1) = none; C2: upg(x-1) = some k (then v_take(q) differs from s').
Chain = the calls (b, i), r < i < x, whose value differs between A and A.take x, and the argument of o(r).
For each chain call and k = 0..KMAX:
  o-call: (LBk)  fsD(old, k) <= sh^k(new);  (LBk1) fsD(old, k) < sh^(k+1)(new);  (UBk) sh^k(new) <= old
  v-call: the same with shf in place of sh.
Also: v_A(i) > V (guarded) at every chain column; the term statement fsD(X, k+1) <= sh(fsD(X, k)) at X = arg o_A(r).
usage: CAP=2000 ALL=1 nice -n 15 python3 p6_cchain.py"""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
import probe as PL
import ytosk_eval as Y
import trio
from pv2 import load
KMAX = int(os.environ.get('KMAX', '3'))
le = PL.le
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
def shf(V, V2, s): return Y.add(V2, sh(V, V2, Y.sub(s, V)))
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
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
    T1 = Ctx(M[:-1])
    if not T1.ok: return cnt, ex
    N2 = [tuple(c) for c in trio.expand([list(c) for c in M], 2)]
    CN = Ctx(N2)
    if not CN.ok: return cnt, ex
    cc = 'C1' if CA.upg(x - 1) is None else 'C2'
    cnt[cc] += 1
    V = CA.v(r); s1 = CN.v(q)
    note('%s v_take(q) = s1' % cc, T1.v(q) == s1)
    _note = note
    def note(key, ok, info=None): _note(cc + ' ' + key, ok, info)
    def it(f, t, k):
        for _ in range(k): t = f(t)
        return t
    fo = lambda t: sh(V, s1, t); fv = lambda t: shf(V, s1, t)
    chain = []
    for i in range(r + 1, x):
        if CA.o(i) != T1.o(i): chain.append(('o', i, CA.o(i), T1.o(i)))
        if CA.v(i) != T1.v(i): chain.append(('v', i, CA.v(i), T1.v(i)))
    chain.append(('X', r, CA.o(r)[1], T1.o(r)[1]))
    for (b, i, old, new) in chain:
        f = fv if b == 'v' else fo
        tag = {'o': 'o', 'v': 'v', 'X': 'arg r'}[b]
        if b != 'X': note('chain column guarded (v_A(i) > V)', lt(V, CA.v(i)), (b, i))
        if b == 'v': note('v-call: V <= new', le(V, new), (b, i))
        for k in range(KMAX + 1):
            F = PL.fsD(old, natT(k))
            note('%s LBk: fsD(old,k) <= f^k(new)' % tag, le(F, it(f, new, k)), (b, i, k))
            note('%s LBk1: fsD(old,k) < f^(k+1)(new)' % tag, lt(F, it(f, new, k + 1)), (b, i, k))
            note('%s UBk: f^k(new) <= old' % tag, le(it(f, new, k), old), (b, i, k))
            note('%s UBk1: f^(k+1)(new) <= old' % tag, le(it(f, new, k + 1), old), (b, i, k))
    XM = CA.o(r)[1]
    for k in range(KMAX):
        note('term: fsD(X_M,k+1) <= sh(fsD(X_M,k))', le(PL.fsD(XM, natT(k + 1)), fo(PL.fsD(XM, natT(k)))), (k,))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0')); NP = int(os.environ.get('NP', '2'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if os.environ.get('ALL', '0') != '1': sets = [f for f in sets if f.split('/')[-1] in names]
    else: sets = [f for f in sets if os.path.getsize(f) < 100 * 1024 * 1024]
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
