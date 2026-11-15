"""qn-dom-f / vra-qn-dom: field-by-field measurement of T2SeedQNDomF and T2VRAQNDom (2026-11-15, agent QN).

Configuration qn: M < SRO, x last column with e2 = 1, r = P_2(x), q = P_0(x) != r, CL_M(r) = Lc ++ [q].
V = v(r), s' = qnS = V + omega(W0), W0 = 1 + sum of the bump terms of the children of q before x, B = spArg(V, 0, sum o(Lc)).

For every level u <= V (cuts: the subscripts occurring in V, s', B, v(q), plus 0 and V) and every g in comps(u, s'):
  class 'V'    : g in comps(u, V)                       (trivial: last disjunct)
  class 'Om'   : g <= Omega_{s'}
  class 'B'    : g <= B
  class 'cB'   : g <= some d in comps(u, B)
  class 'cV'   : g <= some d in comps(u, V)
  class 'z'    : g = 0
The first class that applies in the order V, z, Om, B, cV, cB is counted, separately for
  F   (all cuts u <= V, only when Lc != [])   -> fail if none of V z Om B cV cB
  VRA (u in LevAt M r, u <= V, any Lc)        -> fail if none of V Om B cV
usage: CAP=6000 python3 qn1.py SETNAME...   (no names: all sets below 100 MB)"""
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

def measure(matrix):
    M = [tuple(c) for c in matrix]; cnt = collections.Counter(); ex = {}
    def keep(key, info=None):
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if not (clM and clM[-1] == q): return cnt, ex
    V = C.v(r); vq = C.v(q)
    W0 = sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])
    om = Y.omega(W0)
    S = Y.add(V, om)
    OmS = (S, Z, Z)
    Lc = clM[:-1]
    B = spa(V, sumN([C.o(d) for d in Lc]))
    tag = 'Lc' if Lc else 'noLc'
    cnt['frames.' + tag] += 1
    us = set([Z, V]); levels(V, us); levels(S, us); levels(B, us); levels(vq, us)
    cuts = [u for u in us if not lt(V, u)]
    fM, pM = frames(C)
    lev = [u for u in (pM[r] | {V}) if not lt(V, u)]
    def cls(u, g, withz, withcB):
        if g in comps(u, V): return 'V'
        if withz and g == Z: return 'z'
        if le(g, OmS): return 'Om'
        if le(g, B): return 'B'
        if any(le(g, d) for d in comps(u, V)): return 'cV'
        if withcB and any(le(g, d) for d in comps(u, B)): return 'cB'
        return 'FAIL'
    if Lc:
        for u in cuts:
            for g in comps(u, S):
                c = cls(u, g, True, True)
                cnt['F.' + c] += 1
                if c in ('B', 'cV', 'cB', 'FAIL'): keep('F.' + c, dict(u=Y.tstr(u), g=Y.tstr(g), S=Y.tstr(S), B=Y.tstr(B), V=Y.tstr(V)))
    for u in lev:
        for g in comps(u, S):
            c = cls(u, g, False, False)
            cnt['VRA.%s.%s' % (tag, c)] += 1
            if c in ('B', 'cV', 'FAIL'): keep('VRA.%s.%s' % (tag, c), dict(u=Y.tstr(u), g=Y.tstr(g), S=Y.tstr(S), B=Y.tstr(B), V=Y.tstr(V)))
    # structure: the level of omega(W0), is W0 below epsilon_0
    cnt['lev(om)=0' if om[0] == Z else ('lev(om)=V' if om[0] == V else 'lev(om) in (0,V)')] += 1
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names: sets = [f for f in sets if f.split('/')[-1][:-4] in names]
    else: sets = [f for f in sets if os.path.getsize(f) < 100e6]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print(f.split('/')[-1], len(data), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
