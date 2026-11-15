"""t1-qn-inputs / qn-carry: the residual QnVsf (the condition of VSmallF at the changed D children), measured.
Sources: standard M below SRO, last column x of type t = 1 with P_0(x) != r.  n = 2, 3, N = M[n], true valuations.
For every i < x, every split CL M i = Lc ++ c :: R with v(c) in D and c < x:
  every component g of v_N(c) at the level v_M(i) satisfies  g <= Om_{v_N(c)}  or  g <= spArg(v_M(i), 0, sum o_M(Lc)).
Counted separately: 'clean' = no bad call at the seed level (zeta_0), 'dirty' = a bad call at the seed level.
The residual of the Lean theorem asks it only in the clean case.
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_vsf.py   (CAP=0: whole sets)"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A; Q = F.Q; E = F.E
from probe_inv3_prefix import Z, lt, le, fsD, summ, spa, sumN
from lhd_exact import comps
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
    D = A._dep(C, x); Ar = C.o(r)
    T = A.ctx(M[:x]); mu, br, _ = Ar; seed = T.o(r); Az = fsD(Ar, seed)
    dirty = any((False, i) in D and E.bad_shape(C, i) and C.bumpW(i) == Ar and C.e12(i)
                and any(lt(t, Ar) and not lt(t, Az) for t in summ(C.vOpt1(i))) for i in range(x))
    tag = 'dirty' if dirty else 'clean'
    cnt['qn.sources ' + tag] += 1
    frames = []
    for i in range(x):
        cl = C.CL(i)
        for j, c in enumerate(cl):
            if c < x and (False, c) in D: frames.append((i, c, cl[:j]))
    if not frames: return cnt, ex
    for n in (2, 3):
        N = list(map(tuple, B.trio.expand([list(c) for c in M], n))); CN = A.ctx(N)
        for i, c, Lc in frames:
            a = C.v(i); b = spa(a, sumN([C.o(d) for d in Lc])); vc = CN.v(c)
            note('vsf ' + tag, all(le(g, (vc, Z, Z)) or le(g, b) for g in comps(a, vc)), (n, i, c))
            cnt['vsf components ' + tag] += len(comps(a, vc))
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
        print(json.dumps({'set': f.split('/')[-1], 'n': len(ms), 'cum': dict(tot)}), flush=True)
    print('=== totals over %d sets, %d matrices (CAP=%d)' % (len(sets), nm, CAP))
    for k in sorted(tot): print(k, tot[k])
    print('=== smallest failures')
    for k in sorted(exs): print(k, exs[k])
