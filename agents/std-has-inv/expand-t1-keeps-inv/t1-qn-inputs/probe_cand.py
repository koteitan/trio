"""t1-qn-inputs: the residual QnCand, measured.
Candidate = column i < x with DepX M x false i, BadShape1 M i, bumpW M rho i = o(r)  (no level m, no index zeta).
Clauses (each counted separately):
  e2    : entry M 2 i != 0
  vlt   : V = v(P_1 i) < A = o(r)
  kid   : every k in children(j), j in children(i) with col j = bump i, DepX true k  ->  k = r
  kidex : such a k exists (by VShape; not a clause of the residual)
  lhd   : every summand q of V with q < A satisfies q <| A
Also counted: 'inn witnesses' = the tuples (c, i) of the hypotheses of TPLoSXIn at n = 2, 3 (zeta = gamS(n-2)).
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_cand.py"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A; Q = F.Q; E = F.E
from probe_inv3_prefix import Z, lt, le, fsD, summ, split, succ, last, isSucc, ohole, holelev
from lhd_exact import lhd
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def one(M):
    M = list(map(tuple, M)); cnt = collections.Counter(); ex = {}
    def note(k, ok, info=None):
        cnt[k + '.cases'] += 1
        if not ok:
            cnt[k + '.FAIL'] += 1
            if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), repr(info)[:300])
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    x = len(M) - 1
    if not M[x][1] or M[x][2]: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(1, x); q = C.e.par(0, x)
    if r is None or q == r: return cnt, ex
    cnt['qn.sources'] += 1
    D = A._dep(C, x); Ar = C.o(r)
    cand = [i for i in range(x) if (False, i) in D and E.bad_shape(C, i) and C.bumpW(i) == Ar]
    for i in cand:
        note('cand.e2', M[i][2] != 0, (i, r, x))
        V = C.vOpt1(i)
        note('cand.vlt', lt(V, Ar), (i, r, x))
        ks = [k for j in C.ch(i) if M[j] == C.e.bump(i) for k in C.ch(j) if (True, k) in D]
        note('cand.kidex', len(ks) > 0, (i, r, x))
        for k in ks: note('cand.kid', k == r, (i, k, r, x))
        for t in summ(V):
            if lt(t, Ar): note('cand.lhd', lhd(t, Ar), (i, r, x))
        cnt['cand: #summands of V = %d' % min(len(summ(V)), 5)] += 1
        cnt['cand: r - i = %d' % min(r - i, 9)] += 1
    if not cand: return cnt, ex
    T = A.ctx(M[:x]); mu, br, _ = Ar; seed = T.o(r)
    for n in (2, 3):
        eta = Q.gamS(mu, br, seed, n - 2)
        for c in range(x):
            if (True, c) not in D: continue
            s, y, _ = C.o(c); l = last(y)
            if not l or l[1] != Z or isSucc(l[0]) or not ohole(l[0]) or holelev(y) != mu or split(y, (succ(s), Z, Z))[1] != Z: continue
            aa = l[0]
            if not lt((fsD(aa, eta), Z, Z), (succ(s), Z, Z)): continue
            for i in cand:
                mm = C.e.par(0, i)
                if mm is not None and Q.anc0(C, c, mm) and aa == C.bumpW(i) and not lt(C.vOpt1(i), s):
                    cnt['inn witnesses'] += 1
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
    BIG = ('std_b', 'expPt2', 'ext2n2', 'ext2.pkl', 't2ext', 'graftA3', 'graftQ3')
    if os.environ.get('SETS'): sets = [s for s in sets if any(t in s for t in os.environ['SETS'].split(','))]
    else: sets = [s for s in sets if not any(t in s for t in BIG)]
    tot = collections.Counter(); exs = {}; nm = 0
    for f in sets:
        ms = A.load(f)
        if CAP: ms = ms[:CAP]
        nm += len(ms)
        with Pool(NP) as pool:
            for c, e in pool.imap_unordered(work, [ms[j:j + 50] for j in range(0, len(ms), 50)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
        print(json.dumps({'set': f.split('/')[-1], 'n': len(ms), 'cum': dict(tot)}), flush=True)
    print('=== totals over %d sets, %d matrices (CAP=%d)' % (len(sets), nm, CAP))
    for k in sorted(tot): print(k, tot[k])
    print('=== smallest failures')
    for k in sorted(exs): print(k, exs[k])
