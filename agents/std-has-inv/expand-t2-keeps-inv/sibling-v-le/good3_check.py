"""HGood (V3ASibGood) on samples, 2026-11-16: Good3 of M, M[2], M[3] for the matrices M below SRO of each set.
Good3 as in tools/probe_inv3_prefix.inv_fields: for every column i, o(i) and v(i) are in standard form, and the
values of the counted children of i do not increase from left to right.
Run:  nice -n 15 python3 good3_check.py SMALL      (the 79 sets other than the 7 large ones)
      flock <bigset.flock> nice -n 15 python3 good3_check.py <set names>   (CAP matrices of each set, default 1500)"""
from common import *
import random, time
def good3(C):
    M = C.M; bad = 0
    for i in range(len(M)):
        if not (isOT(C.o(i)) and isOT(C.v(i))): bad += 1
        if not PP.dec([t for t in (C.cnt(i, d) for d in C.ch(i)) if t != Z]): bad += 1
    return bad
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 1: return cnt, ex
    Ks = [('M', M)]
    x = len(M) - 1
    if x >= 1 and M[x] != (0, 0, 0):
        for n in (2, 3):
            Ks.append(('M[%d]' % n, [tuple(c) for c in trio.expand([list(c) for c in M], n)]))
    for name, K in Ks:
        C = Ctx(K)
        if not C.ok:
            cnt[name + ' does not evaluate'] += 1
            ex.setdefault(name + ' does not evaluate', (len(M), mstr(M)))
            continue
        b = good3(C)
        cnt['%s Good3=%s' % (name, b == 0)] += 1
        cnt['columns checked'] += len(K)
        if b and (name not in ex or len(M) < ex[name][0]): ex[name] = (len(M), mstr(M))
    return cnt, ex
if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '1500'))
    tot = collections.Counter(); exs = {}
    names = sys.argv[1:]
    if names == ['SMALL']: names = [setname(g) for g in sorted(small_sets(), key=os.path.getsize)]
    for name in names:
        f = [g for g in SETS if setname(g) == name][0]
        t0 = time.time(); data = load(f)
        if len(data) > CAP:
            random.seed(11); data = random.sample(list(data), CAP)
        c1 = collections.Counter()
        for m in data:
            c, e = measure(m); c1.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
        tot.update(c1)
        print(name, 'matrices', len(data), 'failures',
              sum(v for k, v in c1.items() if k.endswith('=False') or 'does not evaluate' in k),
              'sec', int(time.time() - t0), flush=True)
        del data
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
