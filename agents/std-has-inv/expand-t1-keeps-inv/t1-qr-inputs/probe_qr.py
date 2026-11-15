"""t1-qr-inputs: the three fields of QrInputsStepV3, field by field, n = 2, 3.
Sources: standard M below SRO, last column x of type t = 1 with P_0(x) = P_1(x) = r.
  ua  (UAwRA M rho x): the cases i = x - 1 with upg M i = some k, v(k) = V + W, W != 0; strong / weak;
      split by L = x - r (L = 1: the only case the consumer frameMapT1_takeG3 reads) and by k (= r or above r).
  loc (QrLocStepV3), the five conjuncts:
      (a) DQC at the o calls of D and (b) at the v calls of D: counted here only through the necessary
          strict decrease (the witness search is tmp/codex/inv3v3_frame_qn_audit_20261101.py, all 86 sets);
      (c) FStep at every pair (i, c) of D: witness search (eta pool of at most 128 terms), UNRESOLVED if none;
      (d) upgrade: Single(last v(k)), Single(last v_N(k)), DQ eta true (v k) (v_N k) -> DQ eta false of the lasts,
          on the eta pool;
      (e) bump: Single(bumpW), Single(bumpWQ), and a DQ witness for bumpW -> bumpWQ.
      (c), (d), (e) are computed by tmp/codex/inv3v3_qrstep_audit_20261101.py (function one).
  vsf (VSFResQ): the component condition at the changed D children, at the true values of M[n].
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_qr.py   (CAP=0: whole sets)"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_qrstep_audit_20261101 as S
F = S.F; B = F.B; A = B.A; U = F.U
from probe_inv3_prefix import Z, ONE, lt, le, spa, sumN
from lhd_exact import lhd, comps
import invd, ytosk_eval as Y
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def one(M):
    M = list(map(tuple, M)); cnt = collections.Counter(); ex = {}
    def note(k, ok, info=None):
        cnt[k + '.cases'] += 1
        if not ok:
            cnt[k + '.FAIL'] += 1
            if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), repr(info)[:300])
    if len(M) < 2 or not M < B.SRO or M[-1][1] == 0 or M[-1][2] != 0: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    x = len(M) - 1; r = C.e.par(1, x)
    if r is None or C.e.par(0, x) != r: return cnt, ex
    cnt['qr.sources'] += 1
    L = x - r
    cnt['qr.sources L=1' if L == 1 else 'qr.sources L>=2'] += 1
    # ua
    i = x - 1; k1 = C.upg(i)
    if k1 is not None:
        p1 = C.e.par(1, i); V = C.v(p1) if p1 is not None else Z; w = Y.add(V, ONE)
        tag = ('L=1' if L == 1 else 'L>=2') + (',k=r' if k1 == r else (',k<r' if k1 < r else ',k>r'))
        for W in invd.decomps(V, C.v(k1)):
            cnt['ua.cases ' + tag] += 1
            if all(not lt(s, W) or lhd(s, W) for s in invd.summ(V)):
                cnt['ua.strong ' + tag] += 1; continue
            cnt['ua.weak ' + tag] += 1
            note('ua.weak UAwRA ' + tag, U.WCS2A(C.v(i), w), (i, k1))
    # loc (c), (d), (e)
    c2, e2 = S.one(M)
    for k_, v_ in c2.items():
        if k_ not in ('input', 'qr.sources'): cnt['loc.' + k_] += v_
    for k_, v_ in e2.items():
        kk = 'loc.' + k_
        if kk not in ex or len(M) < ex[kk][0]: ex[kk] = (len(M), mstr(M), v_['info'][:300])
    # loc (a), (b) necessary strictness, and vsf
    D = A._dep(C, x)
    for n in (2, 3):
        N = list(map(tuple, B.trio.expand([list(c) for c in M], n))); CN = A.ctx(N)
        for c in range(x + 1):
            if (True, c) in D: note('loc.a strict o', lt(CN.o(c), C.o(c)), (n, c))
        for i2 in range(x):
            if (False, i2) in D: note('loc.b strict v', lt(CN.v(i2), C.v(i2)), (n, i2))
        for i2 in range(x):
            cl = C.CL(i2)
            for j, c in enumerate(cl):
                if c >= x or (False, c) not in D: continue
                a = C.v(i2); b = spa(a, sumN([C.o(d) for d in cl[:j]])); vc = CN.v(c)
                note('vsf', all(le(g, (vc, Z, Z)) or le(g, b) for g in comps(a, vc)), (n, i2, c))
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
            for c, e in pool.imap_unordered(work, [ms[j:j + 20] for j in range(0, len(ms), 20)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
        print(json.dumps({'set': f.split('/')[-1], 'n': len(ms), 'qr': tot.get('qr.sources', 0),
                          'bad': {k: v for k, v in tot.items() if 'FAIL' in k or 'fail' in k or 'UNRESOLVED' in k}}), flush=True)
    print('=== totals over %d sets, %d matrices (CAP=%d)' % (len(sets), nm, CAP))
    for k in sorted(tot): print(k, tot[k])
    print('=== smallest examples of failures / unresolved')
    for k in sorted(exs): print(k, exs[k])
