"""t1-qn-inputs / qn-bad-calls: is o(P_0(r)) = o(r) possible at a q != r source?  (candidate reduction of `kids`)
For every source (standard M below SRO, last column x of type t = 1, P_0(x) != r), p = P_0(r):
  'o(p)=o(r)'           : o(p) == o(r)
  'v(p)=v(r)'           : v(p) == v(r)
  split by: r counted at p or not; a candidate exists or not.
  When o(p) = o(r): does r upgrade to p; is v(r) = 0; is P_1(p) = P_0(p), and row 2 of p.
Also, for every proper row-0 ancestor k of r with o(k) in D: o(k) == o(r)?
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_por.py"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A; Q = F.Q; E = F.E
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
    cand = any((False, i) in D and E.bad_shape(C, i) and C.bumpW(i) == Ar for i in range(x))
    tag = 'cand' if cand else 'nocand'
    p = C.e.par(0, r)
    if p is not None:
        ct = 'counted' if C.counted(p, r) else 'uncounted'
        cnt['p exists %s %s' % (ct, tag)] += 1
        if C.o(p) == Ar:
            note('o(p)=o(r) %s %s' % (ct, tag), (p, r, x))
            note('o(p)=o(r): r upgrades to p' if C.upg(r) == p else 'o(p)=o(r): r does not upgrade to p', (p, r, x))
            note('o(p)=o(r): v(r) %s 0' % ('=' if C.v(r) == () else '!='), (p, r, x))
            note('o(p)=o(r): P1(p)%sP0(p), e2(p)=%d' % ('=' if C.e.par(1, p) == C.e.par(0, p) else '!=', M[p][2]), (p, r, x))
        if C.v(p) == C.v(r): note('v(p)=v(r) %s %s' % (ct, tag), (p, r, x))
        if C.v(p) == C.v(r) and ct == 'counted': 
            cl = C.CL(p)
            note('v(p)=v(r) counted, r %s counted child of p' % ('first' if cl and cl[0] == r else 'later'), (p, r, x))
    k = p
    while k is not None:
        if (True, k) in D:
            cnt['ancestors of r in D'] += 1
            if C.o(k) == Ar: note('ancestor k: o(k)=o(r) %s' % tag, (k, r, x))
        k = C.e.par(0, k)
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
