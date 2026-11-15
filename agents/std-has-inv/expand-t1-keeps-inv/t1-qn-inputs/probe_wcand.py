"""t1-qn-inputs: the v calls of D whose bump term is o(r), with or without the bad shape ('W-candidates').
Sources: standard M below SRO, last column x of type t = 1 with P_0(x) != r.
For every i < x with v(i) in D, rows 1, 2 of i nonzero and bumpW M rho i = o(r):
  how many per source; bad shape or not; r = i + 2; the bump grandchildren in D are [r].
Also: the v calls of D with row 2 zero (upgrade calls) whose value ends with o(r): last v(i) = o(r).
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_wcand.py"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A; Q = F.Q; E = F.E
from probe_inv3_prefix import last
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def one(M):
    M = list(map(tuple, M)); cnt = collections.Counter(); ex = {}
    def note(k, info=None):
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), repr(info)[:200])
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    x = len(M) - 1
    if not M[x][1] or M[x][2]: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(1, x); q = C.e.par(0, x)
    if r is None or q == r: return cnt, ex
    cnt['qn.sources'] += 1
    D = A._dep(C, x); Ar = C.o(r)
    wc = [i for i in range(x) if (False, i) in D and M[i][1] and M[i][2] and C.bumpW(i) == Ar]
    note('W-candidates per source = %d' % len(wc), (wc, r, x))
    for i in wc:
        note('Wcand: bad shape' if E.bad_shape(C, i) else 'Wcand: not bad shape', (i, r, x))
        note('Wcand: r = i + 2' if r == i + 2 else 'Wcand: r != i + 2', (i, r, x))
        ks = [k for j in C.ch(i) if M[j] == C.e.bump(i) for k in C.ch(j) if (True, k) in D]
        note('Wcand: bump grandchildren in D = [r]' if ks == [r] else 'Wcand: bump grandchildren in D != [r]', (i, ks, r, x))
    for i in range(x):
        if (False, i) in D and M[i][1] and not M[i][2] and last(C.v(i)) == Ar:
            note('upgrade call of D with last v = o(r)', (i, r, x))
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
        with Pool(NP, maxtasksperchild=200) as pool:
            for c, e in pool.imap_unordered(work, [ms[j:j + 50] for j in range(0, len(ms), 50)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('=== totals over %d sets, %d matrices (CAP=%d)' % (len(sets), nm, CAP))
    for k in sorted(tot): print(k, tot[k])
    print('=== smallest examples')
    for k in sorted(exs): print(k, exs[k])
