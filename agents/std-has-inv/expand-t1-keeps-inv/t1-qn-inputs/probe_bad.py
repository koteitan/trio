"""t1-qn-inputs: the shape of the bad calls (BadSet) at q != r sources.
For each standard M below SRO with last column of type t = 1 and P_0(x) != r, and n = 2, 3:
the bad calls i (BadSet M x rho r (gamS mu br seed (n-2))), their position relative to r,
the bump grandchildren in D, the window summands.  CAP = first CAP matrices of each set."""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A; Q = F.Q; E = F.E
from probe_inv3_prefix import Z, lt, le, fsD, summ
from lhd_exact import lhd
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def one(M):
    M = list(map(tuple, M)); cnt = collections.Counter(); ex = {}
    def note(k, info):
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), repr(info)[:300])
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    x = len(M) - 1
    if not M[x][1] or M[x][2]: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(1, x); q = C.e.par(0, x)
    if r is None or q == r: return cnt, ex
    cnt['qn.sources'] += 1
    T = A.ctx(M[:x]); D = A._dep(C, x); mu, br, _ = C.o(r); seed = T.o(r)
    cand = [i for i in range(x) if (False, i) in D and E.bad_shape(C, i) and C.bumpW(i) == C.o(r)]
    if cand: cnt['qn.sources with candidates'] += 1
    if mu != Z: cnt['qn.sources v(r)!=0'] += 1
    for i in cand:
        note('cand', (i, r, x))
    for n in (2, 3):
        eta = Q.gamS(mu, br, seed, n - 2); Ar = C.o(r); Az = fsD(Ar, eta)
        BB = {i for i in cand if C.e12(i) and any(lt(t, Ar) and not lt(t, Az) for t in summ(C.vOpt1(i)))}
        if BB: cnt['qn.sources with bad n=%d' % n] += 1
        if len(BB) > 1: note('more than one bad call', (n, sorted(BB), r, x))
        for i in BB:
            m = C.e.par(0, i)
            note('bad', (n, i, m, r, x))
            note('bad: i<r' if i < r else 'bad: i>=r FAIL', (n, i, r))
            note('bad: P1(i)==P0(i)' if C.e.par(1, i) == m else 'bad: P1(i)!=P0(i)', (n, i))
            note('bad: r - i = %d' % min(r - i, 9), (n, i, r))
            js = [j for j in C.ch(i) if M[j] == C.e.bump(i)]
            note('bad: #bump children = %d' % len(js), (n, i))
            for j in js:
                ks = [k for k in C.ch(j) if (True, k) in D]
                note('bad: bump grandchildren in D = %s' % ('[r]' if ks == [r] else ('[]' if not ks else 'other')), (n, i, j, ks, r))
                allk = C.ch(j)
                note('bad: last bump grandchild is r' if allk and allk[-1] == r else 'bad: last bump grandchild not r', (n, i, j, allk, r))
            V = C.vOpt1(i)
            note('bad: V<A' if lt(V, Ar) else 'bad: V>=A FAIL', (n, i))
            ws = [t for t in summ(V) if lt(t, Ar) and not lt(t, Az)]
            note('bad: #window summands = %d' % min(len(ws), 5), (n, i))
            for t in ws:
                note('bad: window lhd' if lhd(t, Ar) else 'bad: window not lhd FAIL', (n, i))
                note('bad: window summand == A[zeta]' if t == Az else 'bad: window summand > A[zeta]', (n, i, t, Az))
            note('bad: #summands of V = %d' % min(len(summ(V)), 5), (n, i))
    return cnt, ex
def work(ms):
    cnt = collections.Counter(); ex = {}
    for M in ms:
        try: c, e = one(M)
        except Exception as err:
            c = collections.Counter({'exception': 1}); e = {'exception': (len(M), mstr(M), repr(err))}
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
    tot = collections.Counter(); exs = {}
    for f in sets:
        ms = A.load(f)[:CAP]
        with Pool(NP) as pool:
            for c, e in pool.imap_unordered(work, [ms[j:j + 50] for j in range(0, len(ms), 50)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
        print(f.split('/')[-1], len(ms), dict(tot).get('qn.sources'), flush=True)
    print('=== totals')
    for k in sorted(tot): print(k, tot[k])
    print('=== smallest examples')
    for k in sorted(exs): print(k, exs[k])
