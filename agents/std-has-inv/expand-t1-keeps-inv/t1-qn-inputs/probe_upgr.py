"""t1-qn-inputs / qn-upg-parent: the residual QnUpgR, measured.
Sources: standard M below SRO, last column x of type t = 1 with P_0(x) != r.   p = P_0(r).
  hyp  : o(p) is in D and o(p) = o(r)                      (the hypothesis of QnUpgR)
  upgR : under hyp, upg M r = some p                        (the conclusion)
Counted separately by: a v call of D with bump term o(r) exists ('W-candidate') or not.
The Lean residual asks QnUpgR only when a W-candidate exists.
Also under hyp: r is the first counted child of p; P_1(p) = P_0(p); row 2 of p is 1; v(p) = v(r).
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_upgr.py   (CAP=0: whole sets)"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def one(M):
    M = list(map(tuple, M)); cnt = collections.Counter(); ex = {}
    def note(k, ok, info=None):
        cnt[k + '.cases'] += 1
        if not ok:
            cnt[k + '.FAIL'] += 1
            if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), repr(info)[:200])
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    x = len(M) - 1
    if not M[x][1] or M[x][2]: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(1, x); q = C.e.par(0, x)
    if r is None or q == r: return cnt, ex
    D = A._dep(C, x); Ar = C.o(r)
    wc = any((False, i) in D and M[i][1] and M[i][2] and C.bumpW(i) == Ar for i in range(x))
    tag = 'with W-candidate' if wc else 'without W-candidate'
    cnt['qn.sources ' + tag] += 1
    p = C.e.par(0, r)
    if p is None or (True, p) not in D or C.o(p) != Ar: return cnt, ex
    cnt['hyp ' + tag] += 1
    note('upgR ' + tag, C.upg(r) == p, (p, r, x))
    cl = C.CL(p)
    note('hyp: r is the first counted child of p', bool(cl) and cl[0] == r, (p, r, x))
    note('hyp: P1(p) = P0(p)', C.e.par(1, p) == C.e.par(0, p), (p, r, x))
    note('hyp: row 2 of p is 1', M[p][2] == 1, (p, r, x))
    note('hyp: v(p) = v(r)', C.v(p) == C.v(r), (p, r, x))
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
    if os.environ.get('SETS') == 'BIG': sets = [s for s in sets if any(t in s for t in BIG)]
    elif os.environ.get('SETS'): sets = [s for s in sets if any(t in s for t in os.environ['SETS'].split(','))]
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
