"""t1-qn-inputs: the residual QnWit (the witness of TPLoSXIn is a bad call), measured, n = 2, 3.
Witness tuple = (c, i) with the hypotheses of WfQnH3.TPLoSXIn at zeta = gamS mu br seed (n-2):
  c < x, DepX true c, i < x, DepX false i, BadShape1 M i, m = P_0(i), Anc0 c m, o(c) = psi_s(y),
  split(y, Om_{s+1}).2 = 0, last y = Om_a, a not a successor, OHole a, holeLev y = mu, a = bumpW i = o(r),
  not (v(P_1 i) < s), Om_{a[zeta]} < Om_{s+1}.
Checked at each tuple:
  wit.bad : i in BadSet M x rho r zeta          (the residual QnWit)
  wit.vlt : v(P_1 i) < o(r)                     (with e2: equivalent to wit.bad by WfQnA19.witness_bad)
  wit.e2  : entry M 2 i != 0
  inn     : (true, c) in the closure DepXB of BadSet   (the field inn itself)
Also counted: whether c = P_0(i) or c is a proper ancestor of P_0(i).
Checked at each bad call i (BadSet at n = 2, 3):
  bad.before : i < r;   bad.kids : bump grandchildren in D are >= r;   bad.kideq : they are = r
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_wit.py   (CAP=0: whole sets)"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A; Q = F.Q; E = F.E
from probe_inv3_prefix import Z, lt, le, fsD, summ, split, succ, last, isSucc, ohole, holelev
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
    if not cand: return cnt, ex
    T = A.ctx(M[:x]); mu, br, _ = Ar; seed = T.o(r)
    for n in (2, 3):
        eta = Q.gamS(mu, br, seed, n - 2); Az = fsD(Ar, eta)
        BB = {i for i in cand if C.e12(i) and any(lt(t, Ar) and not lt(t, Az) for t in summ(C.vOpt1(i)))}
        DB = Q.closure(C, {(False, i) for i in BB}, x)
        for i in BB:
            note('bad.before', i < r, (n, i, r))
            for j in C.ch(i):
                if M[j] != C.e.bump(i): continue
                for k in C.ch(j):
                    if (True, k) in D:
                        note('bad.kids', r <= k, (n, i, j, k)); note('bad.kideq', r == k, (n, i, j, k))
        for c in range(x):
            if (True, c) not in D: continue
            s, y, _ = C.o(c); l = last(y)
            if not l or l[1] != Z or isSucc(l[0]) or not ohole(l[0]) or holelev(y) != mu or split(y, (succ(s), Z, Z))[1] != Z: continue
            aa = l[0]
            if not lt((fsD(aa, eta), Z, Z), (succ(s), Z, Z)): continue
            for i in cand:
                mm = C.e.par(0, i)
                if mm is not None and Q.anc0(C, c, mm) and aa == C.bumpW(i) and not lt(C.vOpt1(i), s):
                    cnt['wit: c = P0(i)' if c == mm else 'wit: c a proper ancestor of P0(i)'] += 1
                    if c != mm: cnt['wit: proper ancestor, v(c) %s v(P0 i)' % ('<' if lt(C.v(c), C.v(mm)) else ('=' if C.v(c) == C.v(mm) else '>'))] += 1
                    note('wit.bad', i in BB, (n, c, i))
                    note('wit.vlt', lt(C.vOpt1(i), Ar), (n, c, i))
                    note('wit.e2', M[i][2] != 0, (n, c, i))
                    note('inn', (True, c) in DB, (n, c, i))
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
