"""Is the statement QRNoSwitchD itself true off the recorded shapes?  Random surgery on the collected open instances
(qrd_*.json): insert / delete / change one column after r (up to DEPTH rounds), keep the standard matrices (yaBMS)
that are again open instances (case qr, no upgrade to x, upg(x-1) != none, B' != 0, the trigger at c in M), and test
  B' < y'   (y' = the argument of o_T(c), T = M.take x),   and the consumer's inequality X <= B.
usage: gen_qrd.py <seed> <rounds>"""
import sys, json, glob, random, collections, os, subprocess
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, sumN, spa, step
import ytosk_eval2 as Y2
import ytosk_eval as Y
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
stdc = {}
def isstd(M):
    k = tuple(M)
    if k not in stdc:
        stdc[k] = subprocess.run([BMS, '-s', mstr(M)], capture_output=True, text=True).stdout.strip() == '1'
    return stdc[k]
def frame(M):
    """None, or (r, c, Bp, C) if M is an open instance."""
    x = len(M) - 1
    if x < 3 or M[x][2] != 1 or not M < SRO: return None
    e = Y2.Ev2(M)
    r = e.par(2, x)
    if r is None or e.par(0, x) != r: return None
    if e._upg[x - 1] is None: return None
    if any(e._upg[i] == x for i in range(x)): return None
    C = Ctx(M)
    if not C.ok: return None
    cl = C.CL(r)
    if len(cl) < 2 or cl[-1] != x: return None
    c = cl[-2]; oM = C.o(c); a = C.v(r)
    Bp = spa(a, sumN([C.o(d) for d in cl[:-2]]))
    if Bp == Z: return None
    if not (lt(Bp, oM[1]) and lt((a, Z, Z), (oM[0], oM[1], Z))): return None
    return r, c, Bp, C
seed = int(sys.argv[1]); rounds = int(sys.argv[2]); random.seed(seed)
base = {}
for f in sorted(glob.glob('qrd_*.json')):
    for M, r, c in json.load(open(f)): base[tuple(map(tuple, M))] = 1
rof = {}
for f in sorted(glob.glob('qrd_*.json')):
    for M, r, c in json.load(open(f)): rof[tuple(map(tuple, M))] = r
pool = [list(M) for M in base]
seen = set(base); cnt = collections.Counter(); ex = {}
def note(k, M, info=None):
    cnt[k] += 1
    if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
def mutate(M, r):
    x = len(M) - 1; M = list(M)
    kind = random.choice(['ins', 'ins', 'del', 'chg', 'dup'])
    if kind == 'ins':
        i = random.randint(r + 1, x)
        d = random.randint(M[r][0] + 1, M[i - 1][0] + 1)
        c = (d, random.randint(0, max(t[1] for t in M) + 1), random.randint(0, 1))
        if c[1] == 0 and c[2] == 1: return None
        return M[:i] + [c] + M[i:]
    if kind == 'del':
        if x - r < 4: return None
        i = random.randint(r + 1, x - 1)
        return M[:i] + M[i + 1:]
    if kind == 'chg':
        i = random.randint(r + 1, x - 1); c = list(M[i]); j = random.randint(0, 2)
        c[j] = max(0, c[j] + random.choice([-1, 1]))
        if c[2] > 1 or (c[1] == 0 and c[2] == 1): return None
        return M[:i] + [tuple(c)] + M[i + 1:]
    i = random.randint(r + 1, x - 1); j = random.randint(i + 1, x)
    return M[:j] + M[i:j] + M[j:]
found = []
for t in range(rounds):
    M = random.choice(pool)
    if t % 2000 == 0 and t: print('progress', t, 'new', len(found), dict(cnt), flush=True)
    N = mutate(M, rof[tuple(M)])
    if N is None or tuple(N) in seen or len(N) > 70: continue
    seen.add(tuple(N))
    if not N < SRO or not isstd(N): cnt['not std'] += 1; continue
    fr = frame(N)
    if fr is None: cnt['not an open instance'] += 1; continue
    r, c, Bp, C = fr
    T = Ctx(N[:-1])
    if not T.ok: cnt['T unresolved'] += 1; continue
    pool.append(N); found.append([list(tt) for tt in N]); rof[tuple(N)] = r
    cl = C.CL(r); a = C.v(r)
    s, y, _ = C.o(c); s2, y2, _ = T.o(c)
    note('new open instances', N)
    note('len(L\') = %d' % min(len(cl) - 2, 3), N)
    note('oT(c) = oM(c): %s' % (T.o(c) == C.o(c)), N)
    if y2 == Z: note('y\' = 0', N); continue
    note('QRNoSwitchD (B\' < y\'): %s' % lt(Bp, y2), N, (r, c, Y.tstr(Bp), Y.tstr(y), Y.tstr(y2)))
    note('same subscript: %s' % (s == s2), N)
    note('X <= B: %s' % le(step(a, Bp, s2, y2), step(a, Bp, s, y)), N)
print('seed', seed, 'rounds', rounds, 'base', len(base), 'new', len(found))
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()):
    if 'False' in k or k == 'new open instances': print('EX', k, v)
json.dump(found, open('gen_qrd_%d.json' % seed, 'w'))
