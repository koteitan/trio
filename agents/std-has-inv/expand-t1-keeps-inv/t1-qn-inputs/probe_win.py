"""t1-qn-inputs / qn-bad-calls: is the window summand of a bad call a term of the chain?
For every bad call i at the seed (standard M below SRO, source with q != r) and every summand t of V_i with
A[seed] <= t < A:  is t = zeta_k = gamS(mu, br, seed, k) for some k <= KMAX (zeta_0 = seed, zeta_{k+1} = A[zeta_k])?
Also: is t = psi_mu(y) with br[seed] <= y < br, and the position of t among the chain terms.
usage: CAP=6000 NP=2 SETS=graftQ1,graftQ2 python3 probe_win.py"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A; Q = F.Q; E = F.E
from probe_inv3_prefix import Z, lt, le, fsD, summ
KMAX = 8
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def one(M):
    M = list(map(tuple, M)); cnt = collections.Counter(); ex = {}
    def note(k, info):
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), repr(info)[:200])
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    x = len(M) - 1
    if not M[x][1] or M[x][2]: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(1, x); q = C.e.par(0, x)
    if r is None or q == r: return cnt, ex
    T = A.ctx(M[:x]); D = A._dep(C, x); mu, br, _ = C.o(r); seed = T.o(r); Ar = C.o(r)
    cand = [i for i in range(x) if (False, i) in D and E.bad_shape(C, i) and C.bumpW(i) == Ar]
    if not cand: return cnt, ex
    Az = fsD(Ar, seed)
    chain = [Q.gamS(mu, br, seed, k) for k in range(KMAX + 1)]
    for i in cand:
        if not C.e12(i): continue
        ws = [t for t in summ(C.vOpt1(i)) if lt(t, Ar) and not lt(t, Az)]
        for t in ws:
            cnt['window summands at bad calls (seed)'] += 1
            ks = [k for k, zk in enumerate(chain) if zk == t]
            if ks: note('window summand = zeta_%d' % ks[0], (i, r, x))
            else:
                below = sum(1 for zk in chain if lt(zk, t))
                note('window summand is not a chain term (between zeta_%d and zeta_%d)' % (below - 1, below), (i, r, x))
            note('window summand has subscript mu' if t[0] == mu else 'window summand has another subscript', (i, r, x))
    return cnt, ex
def work(ms):
    cnt = collections.Counter(); ex = {}
    for M in ms:
        try: c, e = one(M)
        except Exception as err:
            c = collections.Counter({'exception.FAIL': 1}); e = {'exception': (len(M), mstr(M), repr(err))}
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '6000')); NP = int(os.environ.get('NP', '2'))
    sets = json.load(open(ROOT + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    sets = [s for s in sets if any(t in s for t in os.environ.get('SETS', 'graftQ1,graftQ2').split(','))]
    tot = collections.Counter(); exs = {}; nm = 0
    for f in sets:
        ms = A.load(f)
        if CAP: ms = ms[:CAP]
        nm += len(ms)
        with Pool(NP, maxtasksperchild=200) as pool:
            for c, e in pool.imap_unordered(work, [ms[j:j + 50] for j in range(0, len(ms), 50)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('=== totals over %d sets, %d matrices (CAP=%d)' % (len(sets), nm, CAP))
    for k in sorted(tot): print(k, tot[k])
    print('=== smallest examples')
    for k in sorted(exs): print(k, exs[k])
