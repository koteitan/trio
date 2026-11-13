"""QRNoSwitch leaf substitution (2026-11-14): l = o_M(x-1), l' = o_T(x-1).
 (S) y' == y[l -> l'] (replace every subterm equal to l).
 (P) position condition: let p1 = first DFS difference of (B', y) (path over s/a/r); no occurrence of l in y at a position
     that is a proper prefix of p1 or DFS-before p1 (occurrences inside y|p1 or after p1 are fine)."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, sumN, spa
import ytosk_eval as Y
from pv2 import load
def subst(t, a, b):
    if t == a: return b
    if t == Z: return Z
    return (subst(t[0], a, b), subst(t[1], a, b), subst(t[2], a, b))
def subst_at(t, l2, paths, path=()):
    if path in paths: return l2
    if t == Z: return Z
    return tuple(subst_at(t[i], l2, paths, path + (nm,)) for i, nm in enumerate('sar'))
def diff(a, b, path=()):
    if a == b: return None
    if a == Z or b == Z: return path
    for i, nm in enumerate('sar'):
        if a[i] != b[i]: return diff(a[i], b[i], path + (nm,))
def occ(t, l, path=(), out=None):
    if out is None: out = []
    if t == l: out.append(path); return out
    if t == Z: return out
    for i, nm in enumerate('sar'): occ(t[i], l, path + (nm,), out)
    return out
order = {'s': 0, 'a': 1, 'r': 2}
def before(q, p):
    """q is a proper prefix of p, or q is DFS-before p (diverges with a smaller branch)"""
    if len(q) < len(p) and p[:len(q)] == q: return True
    for i in range(min(len(p), len(q))):
        if p[i] != q[i]: return order[q[i]] < order[p[i]]
    return False
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None or C.e.par(0, x) != r: return cnt, ex
    if any(C.upg(i) == x for i in range(x)): return cnt, ex
    cl = C.CL(r)
    if not cl or len(cl) < 2 or cl[-1] != x: return cnt, ex
    c = cl[-2]; oM = C.o(c); a = C.v(r)
    Bp = spa(a, sumN([C.o(d) for d in cl[:-2]]))
    if Bp == Z or not (lt(Bp, oM[1]) and lt((a, Z, Z), (oM[0], oM[1], Z))): return cnt, ex
    if C.upg(x - 1) is None: return cnt, ex
    T = Ctx(M[:-1])
    if not T.ok: return cnt, ex
    y, y2 = oM[1], T.o(c)[1]
    l, l2 = C.o(x - 1), T.o(x - 1)
    cnt['cases'] += 1
    S = (subst(y, l, l2) == y2)
    cnt['(S)=%s' % S] += 1
    p1 = diff(Bp, y)
    occs = occ(y, l)
    cnt['occurrences of l in y=%d' % min(len(occs), 3)] += 1
    P = not any(before(q, p1) for q in occs)
    cnt['(P)=%s' % P] += 1
    cnt['(S) and (P)=%s' % (S and P)] += 1
    import itertools
    good = None
    for k in range(len(occs) + 1):
        for sub in itertools.combinations(occs, k):
            if subst_at(y, l2, set(sub)) == y2:
                good = sub; break
        if good is not None: break
    cnt["(S')=%s" % (good is not None)] += 1
    if good is not None:
        P2 = not any(before(q, p1) for q in good)
        cnt["(S') and (P on replaced)=%s" % P2] += 1
        if not P2 and 'P2' not in ex:
            ex['P2'] = (''.join('(%d,%d,%d)' % t for t in M), Y.tstr(Bp), Y.tstr(l), Y.tstr(l2), Y.tstr(y), Y.tstr(y2), 'p1', ''.join(p1), 'occ', [''.join(q) for q in good])
    elif 'S2' not in ex:
        ex['S2'] = (''.join('(%d,%d,%d)' % t for t in M), Y.tstr(l), Y.tstr(l2), Y.tstr(y), Y.tstr(y2))
    if not S and 'S' not in ex:
        ex['S'] = (''.join('(%d,%d,%d)' % t for t in M), Y.tstr(l), Y.tstr(l2), Y.tstr(y), Y.tstr(y2))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v[0]) < len(exs[k][0]): exs[k] = v
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in exs.items(): print('EX', k, v)
