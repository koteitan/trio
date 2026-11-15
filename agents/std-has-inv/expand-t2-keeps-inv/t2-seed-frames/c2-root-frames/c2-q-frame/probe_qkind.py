"""Case C2: an n-free form of the kind of the frame of q.  PH3cKindG is closed under lowering the argument of the
child (ph3cKindG_squeeze), and the argument Y_n of o_N(q) is below the state X_M of r in M.  So it is enough that
  KindM:  PH3cKindG X' (hi, lo of X_M at Omega_{s'+1}) s'      (X' = the state before q in N, s' = v_N(q)).
Measured here: KindM and its kind; C2QCut (the Lean residual of V3AC2QCut.lean: hi != X' and X' in cutsNSG s' hi);
X' < X_M; Y_n <= X_M.
usage: nice -n 15 python3 probe_qkind.py nmax file.json [...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
import probe_c2res as PR
from probe_c2res import A, trio, Y, Z, ONE, lt, le, lhd, lhdE, summ, mstr, spa, sumN, split, succ, H, comps
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s.%s' % (key, ok)] += 1
        if ok is False and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    cnt['C2 matrices'] += 1
    clM = Lc0 + [c0]; V = C.v(r)
    XM = spa(V, sumN([C.o(d) for d in clM]))
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        cnt['pairs (M, n)'] += 1
        Xp = spa(V, sumN([CN.o(d) for d in clM])); sq, yq, _ = CN.o(q)
        hi, lo = split(XM, (succ(sq), Z, Z))
        note('X\' != 0', Xp != Z, n)
        note('X\' < X_M', lt(Xp, XM), n)
        note('Y_n <= X_M', le(yq, XM), n)
        ok = A.ph3cKindG(Xp, hi, lo, sq)
        note('C2QCut: hi != X\' and X\' in cutsNSG s\' hi', hi != Xp and Xp in A.cutsNSG(sq, hi), n)
        note('KindM: PH3cKindG X\' (split X_M) s\'', ok, n)
        if ok:
            k = 'eq' if hi == Xp else ('pre' if (len(summ(Xp)) < len(summ(hi)) and summ(hi)[:len(summ(Xp))] == summ(Xp)) else 'cut')
            cnt['KindM kind: %s, low part of X_M is 0: %s' % (k, lo == Z)] += 1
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
