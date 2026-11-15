"""Case C2: the columns on the row-0 path from c0 down to q - 1, and the level s' = v_N(q) of the cut.
A proof of C2QCut along the chain of changed calls would enter the arguments of the values o(i) of these columns,
which the G3 grammar allows only if the subscript is >= s'.  Measured:
  s' <= v_M(i) and s' <= v_N(i) for every column i on the path c0 -> ... -> q - 1 (ends included);
  s' <= v_M(q)  (the base: Omega_{s'} is a cut of Omega_{v_M(q)});
  o_N(c0) in cutsHG s' (o_M(c0))  (the cut one level below the state of r).
usage: nice -n 15 python3 probe_qpath.py nmax file.json [...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
import probe_c2res as PR
from probe_c2res import A, trio, Y, Z, ONE, lt, le, mstr
def measure(M, nmax):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s.%s' % (key, ok)] += 1
        if ok is False and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    fr = PR.c2(M)
    if fr is None: return cnt, ex
    C, r, q, Lc0, c0 = fr
    cnt['C2 matrices'] += 1
    path = []; i = q - 1
    while i is not None and i > c0: path.append(i); i = C.e.par(0, i)
    note('q - 1 is in the subtree of c0', i == c0)
    if i != c0: return cnt, ex
    path.append(c0)
    cnt['length of the path c0 .. q - 1: %d' % min(len(path), 6)] += 1
    for n in range(2, nmax + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        cnt['pairs (M, n)'] += 1
        sq = CN.v(q)
        note('s\' <= v_M(q)', le(sq, C.v(q)), n)
        note('s\' <= v_M(i) on the path', all(le(sq, C.v(i)) for i in path), n)
        note('s\' <= v_N(i) on the path', all(le(sq, CN.v(i)) for i in path), n)
        note('o_N(c0) in cutsHG s\' (o_M(c0))', CN.o(c0) in A.cutsHG(sq, C.o(c0)), n)
        note('v_N(q) <= v_N(c0) (siblings)', le(sq, CN.v(c0)), n)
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
