"""t = 0 base frames (2026-11-15). A below SRO, x last column (a,0,0), r = P_0(x), g = P_0(r) (exists), N = A[n].
Classify the frame at g:
  A1: r counted at g in A, and all copy roots counted at g in N
  A2: r counted at g in A, some copy root not counted in N
  B : r is a bump child of g
  P : additionally g is a bump child of p = P_0(g)
For each class: which calls at g / p changed, the sandwich there (eta = natT(n-2)), o1 == omid?"""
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
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][1] != 0 or M[x][2] != 0 or M[x] == (0, 0, 0): return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    r = CA.e.par(0, x); g = CA.e.par(0, r) if r is not None else None
    if g is None: return cnt, ex
    L = x - r
    p = CA.e.par(0, g)
    isB = M[r] == CA.e.bump(g)
    isP = p is not None and M[g] == CA.e.bump(p)
    for n in (2, 3, 4):
        N = [tuple(q) for q in trio.expand([list(q) for q in M], n)]
        CN = Ctx(N)
        if not CN.ok: continue
        eta = natT(n - 2)
        roots = [r + j * L for j in range(n)]
        if isB: cls = 'B'
        else:
            cls = 'A1' if all(CN.counted(g, c) for c in roots) else 'A2'
        if isP: cls += 'P'
        cnt['class %s' % cls] += 1
        if not isB: cnt['pattern n=%d %s' % (n, ''.join('T' if CN.counted(g, c) else 'F' for c in roots))] += 1
        if not isB and not all(CN.counted(g, c) for c in roots): cnt['A2 Y0==0: %s' % (CA.CL(r) == [x])] += 1
        if cls.startswith('A2') and ('A2ex' not in ex or len(M) < ex['A2ex'][0]):
            ex['A2ex'] = (len(M), mstr(M), (n, r, g, [CN.counted(g, c) for c in roots], CN.CL(g), CA.CL(g)))
        omid = CN.o(r); o1 = CN.o(roots[-1])
        note('%s o1 == omid' % cls, o1 == omid, (n,))
        note('%s o1 <= omid' % cls, PL.le(o1, omid), (n,))
        for call in [('o', g), ('v', g)] + ([('v', p), ('o', p)] if p is not None else []):
            old = CA.o(call[1]) if call[0] == 'o' else CA.v(call[1])
            new = CN.o(call[1]) if call[0] == 'o' else CN.v(call[1])
            which = '%s%s' % (call[0], 'g' if call[1] == g else 'p')
            if old == new: cnt['%s %s same' % (cls, which)] += 1; continue
            note('%s %s LB' % (cls, which), PL.le(PL.fsD(old, eta), new), (n, call))
            note('%s %s UB' % (cls, which), lt(new, old), (n, call))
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
