"""Case C2: the invariant that a proof of C2QCutB along the chain of changed calls would carry.
For every column i with r < i < q whose value changes between M and N = M[n] (s' = v_N(q), a0 = v_M(q)):
  o changed, and o(i) is read by another call (i is a counted child of its parent, or a child of a bump child):
              CutA s' a0 (o_M(i)) (o_N(i))          (inner grammar of V3AC2QCutA.lean)
              (the o of a bump child is read by no call; there the relation can fail)
  v changed:  v_M(i) = a0 and v_N(i) = s'  (the base: i reads v(q) through an upgrade),  or
              CutA s' a0 (v_M(i)) (v_N(i))
Also counted: the changed columns are in the subtree of c0; which form a changed v has.
usage: nice -n 15 python3 probe_chaincut.py nmax file.json [...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
import probe_c2res as PR
import probe_qcutl as QL
from probe_c2res import A, trio, mstr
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
        sq = CN.v(q); a0 = C.v(q); memo = {}
        for i in range(r + 1, q):
            anc = i
            while anc is not None and anc > c0: anc = C.e.par(0, anc)
            if CN.o(i) != C.o(i):
                p = C.e.par(0, i); g = C.e.par(0, p) if p is not None else None
                counted = p is not None and i in C.CL(p)
                underbump = g is not None and M[p] == (M[g][0] + 1, M[g][1], 1)
                kind = 'a counted child' if counted else ('a child of a bump child' if underbump else 'not read by any call')
                cnt['changed o, %s' % kind] += 1
                note('a changed column is in the subtree of c0', anc == c0, (n, i))
                ok = any(v == CN.o(i) for v, w in QL.cutsAH(sq, a0, C.o(i), memo))
                if counted or underbump: note('changed o that is read: CutA s\' a0 (o_M i) (o_N i)', ok, (n, i))
                else: cnt['changed o that is not read: CutA %s' % ok] += 1
            if CN.v(i) != C.v(i):
                cnt['changed v'] += 1
                note('a changed column is in the subtree of c0', anc == c0, (n, i))
                base = C.v(i) == a0 and CN.v(i) == sq
                cut = any(v == CN.v(i) for v, w in QL.cutsAH(sq, a0, C.v(i), memo))
                note('changed v: base form or CutA s\' a0 (v_M i) (v_N i)', base or cut, (n, i))
                cnt['changed v: %s' % ('base form (v_M = a0, v_N = s\')' if base else 'CutA' if cut else 'neither')] += 1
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
