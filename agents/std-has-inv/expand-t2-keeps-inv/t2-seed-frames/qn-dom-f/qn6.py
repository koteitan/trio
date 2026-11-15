"""qn-dom-f / vra-qn-dom: the residuals of V3AQNPath.lean, V3AQNCorner.lean and V3AQNLow.lean in their Lean forms (2026-11-15, agent QN).

qn configuration: M < SRO, x last column with e2 = 1, r = P_2(x), q = P_0(x) != r, CL_M(r) = Lc ++ [q].
V = v(r), vq = v_M(q), B = t2B, s' = qnS.  Levels = LevAt M r restricted to u <= V.  Cuts = every subscript occurring in
V, s', B, vq, the levels, 0 and V, restricted to u <= V (comps u depends on u only through these comparisons).
  QNCornerV : B != 0, u a level, g' != 0, g' < Omega_vq, B + g' in comps(u, s')
              -> B + g' <= Omega_s'  or  below a component of V at u
  QNCornerF : B != 0, u a cut with a level u0 <= u, g' != 0, g' < Omega_vq, B + g' in comps(u, s')
              -> B + g' <= Omega_s'  or  below a component of B at u  or  below a component of V at u
  QNLowF    : Lc != [], u a cut with no level u0 <= u, g in comps(u, s'), not g <= Omega_vq
              -> g <= B  or  below a component of B at u  or  below a component of V at u
  QNCornerV2, QNCornerF2 : the same with u (u0) a proper path level of r (PathLvAll) and every summand of B at a level above vq
  QNNoCorner : under the premises of QNCornerV2 there is no such component (an instance is a failure)
  QNLowF2    : QNLowF for the components g that are not components of s' at any level of r
  S1         : (not a residual) at a level of r every component of s' outside comps(u, V) is <= Omega_s' 
  also the two targets themselves: T2VRAQNDom (any Lc), T2SeedQNDomF (Lc != []).
Counts: instances (the premises hold) and failures of each; frames; frames with a cut below every level.
usage: CAP=6000 python3 qn4.py SETNAME...   (no names: all sets below 100 MB)"""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, spa, sumN, levels
from vracopy import frames
import ytosk_eval as Y
from pv2 import load

def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def strip(B, g):
    """g = B + g' -> g' ; None if B is not a summand prefix of g"""
    while B:
        if not g or g[0] != B[0] or g[1] != B[1]: return None
        B = B[2]; g = g[2]
    return g
def par(M, row, i):
    if row == 0:
        q = i - 1
        while q >= 0 and not M[q][0] < M[i][0]: q -= 1
        return q if q >= 0 else None
    q = par(M, row - 1, i)
    while q is not None and not M[q][row] < M[i][row]: q = par(M, row - 1, q)
    return q

def measure(matrix):
    M = [tuple(c) for c in matrix]; cnt = collections.Counter(); ex = {}
    def keep(key, info):
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    x = len(M) - 1
    if x < 1 or M[x][2] == 0 or not M < SRO: return cnt, ex
    r = par(M, 2, x); q = par(M, 0, x)
    if r is None or q is None or q == r: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    clM = C.CL(r)
    if not (clM and clM[-1] == q): return cnt, ex
    V = C.v(r); vq = C.v(q)
    W0 = sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])
    S = Y.add(V, Y.omega(W0))
    Lc = clM[:-1]
    B = spa(V, sumN([C.o(d) for d in Lc]))
    OmS = (S, Z, Z); OmQ = (vq, Z, Z)
    fM, pM = frames(C)
    lev = set(u for u in (pM[r] | {V}) if not lt(V, u))
    plev = set(u for u in pM[r] if not lt(V, u))
    Bsum = []; t = B
    while t: Bsum.append(t); t = t[2]
    allabove = all(lt(vq, b[0]) for b in Bsum)
    if Lc and allabove: cnt['frames.Lc with every summand of B above vq'] += 1
    if Lc and plev: cnt['frames.Lc with a path level'] += 1
    us = set([Z, V]) | lev; levels(V, us); levels(S, us); levels(B, us); levels(vq, us)
    cuts = [u for u in us if not lt(V, u)]
    tag = 'Lc' if Lc else 'noLc'
    cnt['frames.' + tag] += 1
    if B != Z: cnt['frames with B != 0'] += 1
    if Lc and any(all(lt(u, u0) for u0 in lev) for u in cuts): cnt['frames.Lc with a cut below every level'] += 1
    def info(u, g): return dict(u=Y.tstr(u), g=Y.tstr(g), S=Y.tstr(S), B=Y.tstr(B), V=Y.tstr(V), vq=Y.tstr(vq), r=r, q=q)
    for u in cuts:
        cS = comps(u, S); cV = comps(u, V); cB = comps(u, B)
        islev = u in lev
        above = any(le(u0, u) for u0 in lev)
        ispl = u in plev
        pabove = any(le(u0, u) for u0 in plev)
        for g in cS:
            dV = any(le(g, d) for d in cV); dB = any(le(g, d) for d in cB)
            # S1: at a level of r a component of s' outside comps(u, V) is <= Omega_s'
            if islev and g not in cV:
                k1 = 'ok' if le(g, OmS) else ('FAIL (<=B)' if le(g, B) else ('FAIL (cV)' if dV else 'FAIL (none)'))
                cnt['S1.%s.%s' % (tag, k1)] += 1
                if k1 != 'ok': keep('S1 ' + k1, info(u, g))
            # the targets
            if islev:
                ok = le(g, OmS) or le(g, B) or dV
                cnt['T2VRAQNDom.%s.%s' % (tag, 'ok' if ok else 'FAIL')] += 1
                if not ok: keep('T2VRAQNDom FAIL', info(u, g))
            if Lc:
                ok = g == Z or le(g, B) or le(g, OmS) or dB or dV
                cnt['T2SeedQNDomF.%s' % ('ok' if ok else 'FAIL')] += 1
                if not ok: keep('T2SeedQNDomF FAIL', info(u, g))
            # the residuals
            if B != Z:
                g1 = strip(B, g)
                if g1 is not None and g1 != Z and lt(g1, OmQ):
                    if islev:
                        ok = le(g, OmS) or dV
                        cnt['QNCornerV.%s' % ('instance ok' if ok else 'FAIL')] += 1
                        keep('QNCornerV instance' if ok else 'QNCornerV FAIL', info(u, g))
                    if above:
                        ok = le(g, OmS) or dB or dV
                        cnt['QNCornerF.%s' % ('instance ok' if ok else 'FAIL')] += 1
                        keep('QNCornerF instance' if ok else 'QNCornerF FAIL', info(u, g))
                    if allabove and ispl:
                        ok = le(g, OmS) or dV
                        cnt['QNCornerV2.%s' % ('instance ok' if ok else 'FAIL')] += 1
                        cnt['QNNoCorner.FAIL'] += 1
                        keep('QNNoCorner FAIL', info(u, g))
                    if allabove and pabove:
                        ok = le(g, OmS) or dB or dV
                        cnt['QNCornerF2.%s' % ('instance ok' if ok else 'FAIL')] += 1
            if Lc and not above and not le(g, OmQ):
                ok = le(g, B) or dB or dV
                k = 'FAIL' if not ok else 'instance ok (%s)' % ('<=B' if le(g, B) else ('cV' if dV else 'cB'))
                cnt['QNLowF.' + k] += 1
                keep('QNLowF ' + k, info(u, g))
                if not any(g in comps(u0, S) for u0 in lev):
                    cnt['QNLowF2.' + k] += 1
                    keep('QNLowF2 ' + k, info(u, g))
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names == ['BIG']: sets = [f for f in sets if os.path.getsize(f) >= 100e6]
    elif names: sets = [f for f in sets if f.split('/')[-1][:-4] in names]
    else: sets = [f for f in sets if os.path.getsize(f) < 100e6]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print(f.split('/')[-1], len(data), json.dumps(dict(tot)), flush=True)
            del data
    print('FINAL')
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
