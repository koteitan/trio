"""Leaf substitution property (LSP, 2026-11-14): M std, x = last column, T = M.take x.
l = o_M(x-1), l' = o_T(x-1), lam = v_M(x-1), lam' = v_T(x-1).
For every column i < x that is not a row-0 ancestor of x: o_T(i) and v_T(i) are obtained from o_M(i), v_M(i) by replacing
some occurrences of l by l' or of lam by lam' (match below)."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z
import ytosk_eval as Y
from pv2 import load
def match(tM, tT, reps):
    if tM == tT: return True
    for a, b in reps:
        if tM == a and tT == b: return True
    if tM == Z or tT == Z: return False
    return all(match(tM[k], tT[k], reps) for k in range(3))
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 2: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    T = Ctx(M[:-1])
    if not T.ok: return cnt, ex
    px = C.e.par(0, x)
    if px is None or M[x] == C.e.bump(px) or M[px][2] != 0: return cnt, ex
    anc = set(); i = x
    while i is not None: anc.add(i); i = C.e.par(0, i)
    reps = [(C.o(x - 1), T.o(x - 1)), (C.v(x - 1), T.v(x - 1))]
    kind = 'upg' if C.upg(x - 1) is not None else 'noupg'
    cnt[kind + ' mats'] += 1
    bad = False
    for i in range(x - 1):
        if i in anc: continue
        if C.e.par(0, i) in anc and C.e.par(0, i) != px and False: continue
        for tag, f, g in (('o', C.o, T.o), ('v', C.v, T.v)):
            tM, tT = f(i), g(i)
            if tM == tT: continue
            cnt[kind + ' changed ' + tag] += 1
            if match(tM, tT, reps): cnt[kind + ' LSP ok ' + tag] += 1
            else:
                cnt[kind + ' LSP FAIL ' + tag] += 1; bad = True
                k = kind + tag
                if k not in ex or len(M) < len(ex[k][0]):
                    ex[k] = (''.join('(%d,%d,%d)' % t for t in M), i, Y.tstr(tM), Y.tstr(tT), Y.tstr(reps[0][0]), Y.tstr(reps[0][1]))
    cnt[kind + ' mats with fail'] += bad
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(3) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v[0]) < len(exs[k][0]): exs[k] = v
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in exs.items(): print('EX', k, v)
