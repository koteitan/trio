"""QRNoSwitch rightmost-path induction (2026-11-14). At B' > 0 trigger qr frames with upg_M(x-1) = some (D) and also none:
path c = p0 -> p1 -> ... -> pk = x-1 (row-0 ancestors). V = v(d), d the counted sibling before c (L' = [d]).
 stop: first i >= 1 with v_M(p_i) >= V.
 checks: (a) stop exists, (b) for j < stop: p_{j+1} is the first counted child of p_j in M and in T,
 (c) p_stop has a counted child in T, (d) v_T(p_stop) = v_M(p_stop), (e) v_M(p_stop) > V or arg_T(p_stop) != 0."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, sumN, spa
import ytosk_eval as Y
from pv2 import load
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
    if not cl or len(cl) < 3 or cl[-1] != x: return cnt, ex
    c = cl[-2]; oM = C.o(c); a = C.v(r); d = cl[-3]
    Bp = spa(a, sumN([C.o(dd) for dd in cl[:-2]]))
    if Bp == Z or not (lt(Bp, oM[1]) and lt((a, Z, Z), (oM[0], oM[1], Z))): return cnt, ex
    T = Ctx(M[:-1])
    if not T.ok: return cnt, ex
    kind = 'D' if C.upg(x - 1) is not None else 'none'
    path = []
    i = x - 1
    while i is not None and i != c:
        path.append(i); i = C.e.par(0, i)
    if i != c: cnt[kind + ' x-1 not under c'] += 1; return cnt, ex
    path = [c] + path[::-1]
    V = C.v(d)
    stop = next((k for k in range(1, len(path)) if le(V, C.v(path[k]))), None)
    cnt[kind + ' cases'] += 1
    if stop is None:
        cnt[kind + ' no stop'] += 1
        if kind + 'nostop' not in ex: ex[kind + 'nostop'] = ''.join('(%d,%d,%d)' % t for t in M)
        return cnt, ex
    cnt[kind + ' stop depth=%d' % min(stop, 5)] += 1
    okb = all(C.CL(path[j]) and C.CL(path[j])[0] == path[j + 1] and T.CL(path[j]) and T.CL(path[j])[0] == path[j + 1]
              for j in range(stop))
    f = path[stop]
    okc = bool(T.CL(f))
    okd = T.v(f) == C.v(f)
    oke = lt(V, C.v(f)) or (T.o(f)[1] != Z)
    cnt[kind + ' (b)first-counted=%s' % okb] += 1
    cnt[kind + ' (c)T-counted-child=%s' % okc] += 1
    cnt[kind + ' (d)v unchanged=%s' % okd] += 1
    cnt[kind + ' (e)strict=%s' % oke] += 1
    cnt[kind + ' ALL=%s' % (okb and okc and okd and oke)] += 1
    if not (okb and okc and okd and oke) and kind not in ex:
        ex[kind] = (''.join('(%d,%d,%d)' % t for t in M), 'path', path, 'stop', stop, okb, okc, okd, oke)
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
                    if k not in exs or len(str(v)) < len(str(exs[k])): exs[k] = v
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in exs.items(): print('EX', k, v)
