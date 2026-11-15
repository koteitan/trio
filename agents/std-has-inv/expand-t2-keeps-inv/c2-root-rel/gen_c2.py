"""Generate standard C2 matrices that the 86 sets do not contain, by random surgery on recorded C2 matrices.
A recorded C2 matrix is M = P ++ mid ++ Qb with P = M[:r+1], mid = M[r+1:q] (the earlier children of r), Qb = M[q:]
(the block of q, ending with x).  Candidates (T, T2 random standard tails; standardness by yaBMS `bms -s`):
  P ++ mid[:j] ++ T ++ Qb          (cut the middle and continue it)
  P ++ mid ++ T ++ Qb              (continue the middle)
  P ++ T ++ mid ++ Qb              (new earlier children of r)
  P ++ mid ++ Qb[:j] ++ T ++ Qb[j:] (surgery inside the block of q)
  P ++ mid[:j] ++ T ++ Qb[:i] ++ T2 ++ Qb[i:]
A candidate is kept if it is standard, below SRO and a C2 matrix (probe_c2res.c2).
usage: gen_c2.py <seed> <tries> <out.json> <in.json> [<in.json> ...]"""
import sys, os, json, random, subprocess, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_c2res as PR
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
seed = int(sys.argv[1]); tries = int(sys.argv[2]); out = sys.argv[3]
random.seed(seed)
rows = []
for f in sys.argv[4:]:
    for m in json.load(open(f)):
        if isinstance(m, dict): m = m.get('M') or m.get('matrix')
        m = [tuple(c) for c in m]
        if len(m) <= 48: rows.append(m)
stdc = {}
def isstd(M):
    k = tuple(M)
    if k not in stdc:
        r = subprocess.run([BMS, '-s', PR.mstr(M)], capture_output=True, text=True)
        stdc[k] = r.stdout.strip() == '1'
    return stdc[k]
def rand_tail(P, lo, e1max, maxlen):
    """random standard continuation of P by columns with row 0 >= lo."""
    T = []; n = random.randint(1, maxlen)
    while len(T) < n:
        prev = (T[-1][0] if T else P[-1][0])
        cands = [(d, e1, e2) for d in range(lo, prev + 2) for e1 in range(0, e1max + 2) for e2 in (0, 1)
                 if not (e1 == 0 and e2 == 1)]
        random.shuffle(cands)
        for c in cands[:12]:
            if isstd(P + T + [c]): T.append(c); break
        else: break
    return T
cnt = collections.Counter(); found = {}
def test(M, tag):
    k = tuple(M)
    if k in found or len(M) > 64: return
    if not (M < PR.SRO): cnt['cand above SRO'] += 1; return
    fr = PR.c2(M)
    if fr is None: cnt['cand not C2'] += 1; return
    if not isstd(M): cnt['cand not std'] += 1; return
    found[k] = tag; cnt['C2 found by ' + tag] += 1
for t in range(tries):
    M = random.choice(rows)
    fr = PR.c2(M)
    if fr is None: continue
    C, r, q, Lc0, c0 = fr
    P = M[:r + 1]; mid = M[r + 1:q]; Qb = M[q:]; a = M[r][0]; e1c = max(c[1] for c in M[r:])
    mode = random.choice('ABCDE')
    if mode == 'A':
        j = random.randint(1, len(mid)); T = rand_tail(P + mid[:j], a + 2, e1c, random.choice([1, 2, 3, 5]))
        if T: test(P + mid[:j] + T + Qb, 'A cut+tail')
    elif mode == 'B':
        T = rand_tail(P + mid, a + 2, e1c, random.choice([1, 2, 3, 5]))
        if T: test(P + mid + T + Qb, 'B tail')
    elif mode == 'C':
        T = rand_tail(P, a + 1, e1c, random.choice([1, 2, 3, 5]))
        if T: test(P + T + mid + Qb, 'C front')
    elif mode == 'D':
        j = random.randint(1, len(Qb) - 1)
        T = rand_tail(P + mid + Qb[:j], M[q][0] + 1, e1c, random.choice([1, 2, 3]))
        if T: test(P + mid + Qb[:j] + T + Qb[j:], 'D q-block')
    else:
        j = random.randint(1, len(mid)); T = rand_tail(P + mid[:j], a + 2, e1c, random.choice([1, 2, 3]))
        i = random.randint(1, len(Qb) - 1)
        T2 = rand_tail(P + mid[:j] + T + Qb[:i], M[q][0] + 1, e1c, random.choice([1, 2]))
        if T or T2: test(P + mid[:j] + T + Qb[:i] + T2 + Qb[i:], 'E both')
print('seed', seed, 'tries', tries, 'inputs', len(rows), 'distinct new C2 matrices', len(found))
for k, v in sorted(cnt.items()): print(v, k)
json.dump([[list(c) for c in M] for M in found], open(out, 'w'))
