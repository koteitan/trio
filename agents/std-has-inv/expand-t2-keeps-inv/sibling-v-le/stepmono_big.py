"""The two value hypotheses of the basic interface (V3ASibKW: HDropK, StepMonoV3S), 2026-11-16.
For every matrix M below SRO of the sample with at least 2 columns, x the last column:
  n = 1 (HDropK):  for every i < x:  v_{M.take x}(i) <= v_M(i)  and  o_{M.take x}(i) <= o_M(i).
If the last column is not zero, and N = M[n] (n = 2, 3) (StepMonoV3S):
  for every i < x:  v_N(i) <= v_M(i)  and  o_N(i) <= o_M(i);   root(N) < root(M);
  SibColW at N: every pair of adjacent same-column siblings u < w of N has v_N(w) <= v_N(u).
Run:  flock <bigset.flock> nice -n 15 python3 stepmono_big.py <set names>   (CAP matrices of each set, default 1500)
      nice -n 15 python3 stepmono_big.py SMALL   (the 79 sets other than the 7 large ones)"""
from common import *
import random, time
def sib(C, M):
    n = 0; viol = 0
    for p in range(len(M)):
        ch = C.ch(p)
        for a, b in zip(ch, ch[1:]):
            if M[a] == M[b]:
                n += 1
                if not le(C.v(b), C.v(a)): viol += 1
    return n, viol
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1: return cnt, ex
    CM = Ctx(M)
    if not CM.ok: cnt['M does not evaluate'] += 1; return cnt, ex
    C1 = Ctx(M[:x])
    if C1.ok:
        cnt['drops'] += 1
        note('n=1 v_take(i)<=v_M(i) all i<x', all(le(C1.v(i), CM.v(i)) for i in range(x)))
        note('n=1 o_take(i)<=o_M(i) all i<x', all(le(C1.o(i), CM.o(i)) for i in range(x)))
    else: cnt['M.take x does not evaluate'] += 1
    if M[x] == (0, 0, 0): return cnt, ex
    t = 2 if M[x][2] != 0 else (1 if M[x][1] != 0 else 0)
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N does not evaluate'] += 1; break
        cnt['t%d steps' % t] += 1
        note('t%d v_N(i)<=v_M(i) all i<x' % t, all(le(CN.v(i), CM.v(i)) for i in range(x)), (n,))
        note('t%d o_N(i)<=o_M(i) all i<x' % t, all(le(CN.o(i), CM.o(i)) for i in range(x)), (n,))
        note('t%d root(N)<root(M)' % t, lt(CN.e.value(), CM.e.value()), (n,))
        a, b = sib(CN, N); cnt['sibling pairs of N'] += a
        note('SibColW N', b == 0, (n,))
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
        print(name, 'matrices', len(data), 'drops', c1['drops'], 'steps', sum(v for k, v in c1.items() if k.endswith('steps')),
              'failures', sum(v for k, v in c1.items() if k.endswith('=False')), 'sec', int(time.time() - t0), flush=True)
        del data
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
