"""Case C2: the facts of the open lemma T2BelowAtV3U2 that the C2 proofs use, measured directly.
  seed fact   : o_N(r) <| o_M(r)   (exact Lhd z; used for Y <= X_M and H(s', Y) < X_M at the frame of q)
  C2LastShape : o_N(c0) = o_M(c0) or o_N(c0) <| o_M(c0); if v_N(c0) != v_M(c0) then o_M(c0) = psi_{v_M(c0)}(0)
                and v_N(c0) <| v_M(c0)   (used for the frame of c0 at r)
usage: nice -n 15 python3 probe_seedfact.py nmax file.json [...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'c2-root-rel'))
import probe_c2res as PR
from probe_c2res import A, trio, Z, lt, lhd, lhdE, mstr
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s.%s' % (key, ok)] += 1
        if ok is False and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    cnt['C2 matrices'] += 1
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        cnt['pairs (M, n)'] += 1
        note('seed fact: o_N(r) <| o_M(r)', lhd(CN.o(r), C.o(r)), n)
        ok = lhdE(CN.o(c0), C.o(c0))
        if CN.v(c0) != C.v(c0): ok = ok and C.o(c0) == (C.v(c0), Z, Z) and lhd(CN.v(c0), C.v(c0))
        note('C2LastShape', ok, n)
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
