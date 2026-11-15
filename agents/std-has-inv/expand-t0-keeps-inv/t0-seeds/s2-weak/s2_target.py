"""s2-weak: the structure of the weak child in an S2 configuration (2026-11-16, agent T0).
M below SRO, x = last column (a,0,0), r = P_0(x), g = P_0(r), r the bump child of g (rows 1, 2 of g nonzero),
T = M.take x.  A child k < x of r changes weakly (o_T(k) != o_M(k), not v_T(k) <|= v_M(k)).
G0 = sumN(o_M(c)) over the children c < x of r, w' = v_T(k).
Recorded for each such configuration:
  which child (x-1 or not), the upgrade target t of k in M: r, g, another ancestor, none
  v_M(k) = v_M(t)                         (the upgrade copies the subscript)
  o_T(k) = psi_{w'}(0)                    (a leaf)
  SUM: omega^G0 + omega^G0' <| omega^(G0+1)                                       (T0S2SumW)
  H:   with omega^G0 = psi_s(b): every component of omega^G0' at every level is 0, <= b, <= a component of b or of s
       (the hypothesis of lhd_sum_dom, V3T0BadS2.lean; it gives SUM)
  CF:  every component of w' at a level u <= w' is 0 or <= a component of v_M(k)   (the component form of s3-weak)
  CR:  every component of w' at a level u <= w' is 0 or <= a component of v_M(r)   (the second alternative of WCS2)
usage: CAP=0 nice -n 15 python3 s2_target.py OUT.log set1.pkl ...      (one process)"""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds')
from common import *
from pv2 import load
import ytosk_eval2 as Y2
from lhd_exact import comps as comps_x, tmax
def levels(t, acc):
    if not t: return
    acc.add(t[0]); levels(t[0], acc); levels(t[1], acc); levels(t[2], acc)
def dom(w, wlim, cands, us):
    """every component of w at a level u <= wlim is <= some element of cands(u)"""
    for u in us:
        if lt(wlim, u): continue
        cs = cands(u)
        for e in comps_x(u, w):
            if not any(le(e, d) for d in cs): return False
    return True
def measure(m, cnt, ex):
    M = list(map(tuple, m))
    if not M < SRO: return
    x = len(M) - 1
    if x < 2 or M[x][1] != 0 or M[x][2] != 0 or M[x] == (0, 0, 0): return
    e = Y2.Ev2(M)
    r = e.par(0, x)
    if r is None: return
    g = e.par(0, r)
    if g is None: return
    if not (M[r] == e.bump(g) and M[g][1] != 0 and M[g][2] != 0): return
    C = Ctx(M)
    if not C.ok: return
    T = Ctx(M[:x])
    if not T.ok: return
    cnt['S2 configurations'] += 1
    wk = [k for k in C.ch(r) if k < x and T.o(k) != C.o(k) and not lhdE(T.v(k), C.v(k))]
    if not wk: return
    cnt['weak child'] += 1
    def see(key, info=''):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if wk != [x - 1]: see('weak child is not x-1 alone'); return
    k = x - 1
    t = C.upg(k)
    anc = []; j = k
    while j is not None: j = e.par(0, j); anc.append(j)
    if t is None: where = 'none'
    elif t == r: where = 'r'
    elif t == g: where = 'g'
    elif t in anc: where = 'an ancestor above g'
    else: where = 'not an ancestor'
    see('upgrade target of x-1 in M: %s' % where, 'k=%d t=%s r=%d g=%d' % (k, t, r, g))
    if t is not None: see('v_M(k) = v_M(t): %s' % (C.v(k) == C.v(t)))
    w = T.v(k); ot = T.o(k)
    see('o_T(k) is the leaf psi_{w\'}(0): %s' % (ot == (w, Z, Z)))
    G0 = sumN([C.o(c) for c in C.ch(r) if c < x])
    G0p = sumN([T.o(c) for c in T.ch(r)])
    oG, oGp = omega(G0), omega(G0p)
    sO, bO = oG[0], oG[1]
    us = {Z}
    for t_ in (w, C.v(r), C.v(k), oG, oGp): levels(t_, us)
    sm = lhd(app(oG, oGp), omega(app(G0, ONE)))
    h = oG[2] == Z and all(any(le(e_, d) for d in [Z, bO] + comps_x(u, bO) + comps_x(u, sO))
                           for u in us for e_ in comps_x(u, oGp))
    cf = dom(w, w, lambda u: [Z] + comps_x(u, C.v(k)), us)
    cr = dom(w, w, lambda u: [Z] + comps_x(u, C.v(r)), us)
    see('SUM (the sum-level fact): %s' % sm, 'k=%d' % k)
    see('H (the hypothesis of lhd_sum_dom): %s' % h, 'k=%d' % k)
    see('CF (components of w\' are 0 or below a component of v_M(k)): %s' % cf, 'k=%d' % k)
    see('CR (components of w\' are 0 or below a component of v_M(r)): %s' % cr, 'k=%d' % k)
    see('target %s, SUM %s, H %s, CF %s, CR %s, earlier children of r: %s' % (where, sm, h, cf, cr, 'some' if len(T.ch(r)) > 1 else 'none'),
        'k=%d w\'=%s v_M(k)=%s v_M(r)=%s' % (k, tstr(w), tstr(C.v(k)), tstr(C.v(r))))
if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '0'))
    outf = sys.argv[1]
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[2:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}; nm_tot = 0
    with open(outf, 'w') as fo:
        for f in sets:
            nm = f.split('/')[-1]
            if os.path.getsize(f) == 0: continue
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for m in data:
                try: measure(m, tot, exs)
                except Exception as e_:
                    tot['error'] += 1
                    if tot['error'] <= 3: fo.write('error %s %r\n' % (nm, e_))
            nm_tot += len(data)
            fo.write('%s %d weak=%d\n' % (nm, len(data), tot['weak child'])); fo.flush()
        fo.write('TOTAL matrices %d\n' % nm_tot)
        for k, v in sorted(tot.items()): fo.write('  %s: %d\n' % (k, v))
        for k, v in sorted(exs.items()): fo.write('example [%s]: %s  %s\n' % (k, v[1], v[2]))
