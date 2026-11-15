"""D-uniqueness (2026-11-15): D = DepX A x (calls whose value reaches o(x)). For each call u in D, u != (o,x):
the number of direct dependencies of u that are in D. Is it always exactly 1, and is it the walk successor of u?
Also: does every call in D have its value changed in N = A[2], and is every changed call (i < x) in D?"""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
import probe as PL
import trio
from pv2 import load
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def deps(C, M, call):
    k, i = call
    if k == 'o':
        return [('o', c) for c in C.CL(i)] + [('v', i)]
    if M[i][1] == 0: return []
    out = []
    p = C.e.par(1, i)
    if p is not None: out.append(('v', p))
    if M[i][2] == 0:
        u = C.upg(i)
        if u is not None: out.append(('v', u))
    else:
        bb = C.e.bump(i)
        for j in C.ch(i):
            if M[j] == bb:
                out += [('o', k2) for k2 in C.ch(j)]
    return out
def nxt(C, M, call):
    k, i = call
    if k == 'o':
        cl = C.CL(i)
        return ('o', cl[-1]) if cl else ('v', i)
    if M[i][1] == 0: return None
    if M[i][2] == 0:
        u = C.upg(i)
        return ('v', u) if u is not None else None
    js = [j for j in C.ch(i) if M[j] == C.e.bump(i)]
    if not js: return None
    ch = C.ch(js[-1])
    return ('o', ch[-1]) if ch else None
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x] == (0, 0, 0): return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    t = PL.ttype(M); tag = 't%d' % t
    calls = [(k, i) for i in range(len(M)) for k in ('o', 'v')]
    dp = {u: deps(CA, M, u) for u in calls}
    D = {('o', x)}
    ch = True
    while ch:
        ch = False
        for u in calls:
            if u not in D and any(w in D for w in dp[u]): D.add(u); ch = True
    for u in D:
        if u == ('o', x): continue
        ind = [w for w in dp[u] if w in D]
        note('%s %s one dep in D' % (tag, u[0]), len(ind) == 1, (u, ind))
        if len(ind) == 1: note('%s %s dep is walk next' % (tag, u[0]), ind[0] == nxt(CA, M, u), (u, ind))
    N = [tuple(q) for q in trio.expand([list(q) for q in M], 2)]
    CN = Ctx(N)
    if CN.ok:
        for (k, i) in calls:
            if i >= x: continue
            old = CA.o(i) if k == 'o' else CA.v(i)
            new = CN.o(i) if k == 'o' else CN.v(i)
            if (k, i) in D: note('%s D call changed' % tag, old != new, (k, i))
            else: note('%s nonD call same' % tag, old == new, (k, i))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(4) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
