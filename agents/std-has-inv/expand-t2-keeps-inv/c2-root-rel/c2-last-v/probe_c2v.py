"""Case C2: the subscript of the last counted child c0 of r, in M and in N = M[n] (the residual C2LastV), and the
structure a proof would use.  For every C2 matrix and n = 2 .. nmax:
  LhdE (v_N c0) (v_M c0);  the kind of c0 (row 1, row 2, P_1(c0) = r, upgrade of c0);
  when v changes: is c0 of bump type, which bump terms change, the absorption AbsAt M N c0 (WfAbsWEta.lean);
  the values v of the columns <= r (unchanged?).
Usage: nice -n 15 python3 probe_c2v.py nmax file.json [file.json ...]"""
import sys, os, json, collections
R = '/home/koteitan/proofs/trio'
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import probe_c2res as PR
from probe_c2res import A, trio, Y, Z, ONE, lt, le, lhd, lhdE, summ, mstr
W2 = (Z, (Z, Z, ONE), Z)
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s.%s' % (key, ok)] += 1
        if ok is False and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    cnt['C2 matrices'] += 1
    p1 = C.e.par(1, c0)
    kind = 'row1 = %d, row2 = %d, P_1(c0) = r: %s, upg(c0): %s, col c0 = col q: %s' % (
        min(M[c0][1], 1), M[c0][2], p1 == r, 'none' if C.upg(c0) is None else ('next' if C.upg(c0) == c0 + 1 else 'ancestor'),
        M[c0] == M[q])
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: cnt['unresolved N'] += 1; continue
        cnt['pairs (M, n)'] += 1
        note('C2LastV: LhdE(v_N c0, v_M c0)', lhdE(CN.v(c0), C.v(c0)), n)
        ch = CN.v(c0) != C.v(c0)
        cnt['c0: %s; v changed: %s' % (kind, ch)] += 1
        note('v_N(i) = v_M(i) for all i <= r', all(CN.v(i) == C.v(i) for i in range(r + 1)), n)
        if M[c0][1] != 0 and M[c0][2] != 0:
            WM, WN = C.bumpW(c0), CN.bumpW(c0)
            absat = all(lt(t, W2) or lt(t, WN) or not lt(t, WM) or lhd(t, WM) for t in summ(C.vOpt1(c0)))
            note('AbsAt M N c0 (bump type)', absat, n)
            cnt['bump type: W_N = W_M: %s' % (WN == WM)] += 1
            # which bump terms change
            chs = C.ch(c0); bj = [j for j in chs if M[j] == C.e.bump(c0)]
            chg = [j for j in bj if CN.bumpTerm(c0, j) != C.bumpTerm(c0, j)]
            cnt['bump type: changed bump terms: %d of %d, the last child of c0: %s' % (
                len(chg), len(bj), bool(chg) and chg == [chs[-1]])] += 1
            if chg:
                j = chg[-1]; kids = C.ch(j)
                ck = [k for k in kids if CN.o(k) != C.o(k)]
                cnt['bump type: changed grandchildren: %d, the last one only: %s' % (len(ck), ck == [kids[-1]])] += 1
    return cnt, ex
def work(args):
    batch, nmax = args
    tot = collections.Counter(); exs = {}
    for M in batch:
        try: c, e = measure(M, nmax)
        except Exception as err:
            c = collections.Counter({'exception': 1}); e = {'exception': (len(M), mstr(M), repr(err))}
        tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    return tot, exs
if __name__ == '__main__':
    from multiprocessing import Pool
    nmax = int(sys.argv[1]); mats = []; seen = set()
    for f in sys.argv[2:]:
        for m in json.load(open(f)):
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            k = tuple(map(tuple, m))
            if k not in seen: seen.add(k); mats.append(k)
    batches = [(mats[i:i + 10], nmax) for i in range(0, len(mats), 10)]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for c, e in pool.imap_unordered(work, batches):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('files', [f.split('/')[-1] for f in sys.argv[2:]], 'distinct matrices', len(mats), 'nmax', nmax)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
