"""QRNoSwitch via Lhd (2026-11-13): at B' > 0 trigger qr frames, check
 (1) y' <|= y (lhdE), (2) Gap: some level u has g in comps u y' with no h in comps u B' ++ [0], g <= h, (3) y' != B'.
Levels u: 0 and every subscript occurring in y', B'."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, sumN, spa
from lhd_exact import lhdE, comps
import ytosk_eval as Y
from pv2 import load
def subs(t, acc):
    if t == Z: return acc
    acc.add(t[0]); subs(t[0], acc); subs(t[1], acc); subs(t[2], acc); return acc
def gap(y2, B):
    for u in subs(y2, subs(B, {Z})):
        cB = comps(u, B) + [Z]
        for g in comps(u, y2):
            if not any(le(g, h) for h in cB): return True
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
    T = Ctx(M[:-1])
    if not T.ok: return cnt, ex
    y, y2 = oM[1], T.o(c)[1]
    kind = 'D' if C.upg(x - 1) is not None else 'none'
    cnt[kind + ' cases'] += 1
    cnt[kind + ' lhdE(y2,y)=%s' % lhdE(y2, y)] += 1
    g = gap(y2, Bp)
    cnt[kind + ' gap=%s' % g] += 1
    cnt[kind + ' y2!=B=%s' % (y2 != Bp)] += 1
    hd = (y2[0], y2[1], Z) if y2 != Z else Z
    hlt = lt(Bp, hd)
    cnt[kind + ' B<head(y2)=%s gap=%s' % (hlt, g)] += 1
    hy = (y[0], y[1], Z)
    if kind == 'D':
        clc = C.CL(c); e1 = clc[0]
        def anc0(a, i):
            while i is not None and i > a: i = C.e.par(0, i)
            return i == a
        inE1 = anc0(e1, x - 1)
        oe1 = C.o(e1)
        src = 'o(e1)' if hy == oe1 else ('H' if hy != oe1 else '?')
        cnt['D ncl(c)=%d x-1 in subT(e1)=%s head same=%s' % (min(len(clc), 3), inE1, hd == hy)] += 1
        cnt['D head(y) src=%s' % src] += 1
        cnt['D B<head(y)=%s' % lt(Bp, hy)] += 1
    clc = C.CL(c)
    if clc:
        e1 = clc[0]; d = cl[-3] if len(cl) >= 3 else None
        if d is not None:
            vd, ve = C.v(d), C.v(e1)
            rel = 'vd<ve1' if lt(vd, ve) else ('vd=ve1' if vd == ve else 'vd>ve1')
            cnt[kind + ' ' + rel] += 1
            cnt[kind + ' vT(e1)=vM(e1)=%s' % (T.v(e1) == ve)] += 1
            if rel != 'vd<ve1' and (kind + rel) not in ex:
                ex[kind + rel] = (''.join('(%d,%d,%d)' % t for t in M), 'd', d, 'c', c, 'e1', e1, Y.tstr(vd), Y.tstr(ve))
    cnt[kind + ' head(y2)==head(y)=%s' % (hd == hy)] += 1
    if not g and not hlt and kind not in ex:
        ex[kind] = (''.join('(%d,%d,%d)' % t for t in M), Y.tstr(Bp), Y.tstr(y), Y.tstr(y2))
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
