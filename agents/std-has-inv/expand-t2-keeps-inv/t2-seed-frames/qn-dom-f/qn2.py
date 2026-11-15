"""qn-dom-f / vra-qn-dom: collect the hard components (2026-11-15, agent QN).

qn configuration as in qn1.py.  A component g in comps(u, s') (u a cut <= V) is
  old  : g in comps(u, V)
  easy : g = 0 or g <= Omega_{s'}
  hard : otherwise.  For a hard g the disjuncts that hold are recorded:
         B (g <= B), cB (g <= a component of B at u), cV (g <= a component of V at u); none = FAIL.
         'path' marks u in LevAt M r (the levels of T2VRAQNDom).
Also counted: 'OmS!=OmVq' = new components g where (g <= Omega_{s'}) differs from (g <= Omega_{v_M(q)}).
usage: CAP=6000 OUT=hard.json python3 qn2.py SETNAME...   (no names: all sets below 100 MB)"""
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

def qn(M):
    """the qn configuration of M, or None"""
    x = len(M) - 1
    if x < 1 or M[x][2] == 0 or not M < SRO: return None
    C = Ctx(M)
    if not C.ok: return None
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return None
    clM = C.CL(r)
    if not (clM and clM[-1] == q): return None
    V = C.v(r); vq = C.v(q)
    W0 = sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])
    S = Y.add(V, Y.omega(W0))
    Lc = clM[:-1]
    B = spa(V, sumN([C.o(d) for d in Lc]))
    us = set([Z, V]); levels(V, us); levels(S, us); levels(B, us); levels(vq, us)
    cuts = [u for u in us if not lt(V, u)]
    fM, pM = frames(C)
    lev = set(u for u in (pM[r] | {V}) if not lt(V, u))
    return dict(C=C, x=x, r=r, q=q, Lc=Lc, V=V, vq=vq, W0=W0, S=S, B=B, cuts=cuts, lev=lev)

def measure(matrix):
    M = [tuple(c) for c in matrix]; cnt = collections.Counter(); ex = []
    Q = qn(M)
    if Q is None: return cnt, ex
    V, S, B, vq = Q['V'], Q['S'], Q['B'], Q['vq']
    OmS = (S, Z, Z); OmQ = (vq, Z, Z)
    tag = 'Lc' if Q['Lc'] else 'noLc'
    cnt['frames.' + tag] += 1
    hardM = False
    for u in Q['cuts']:
        cV = comps(u, V); cB = comps(u, B); path = u in Q['lev']
        for g in comps(u, S):
            if g in cV: cnt['old'] += 1; continue
            if le(g, OmS) != le(g, OmQ): cnt['OmS!=OmVq'] += 1
            if g == Z or le(g, OmS): cnt['easy'] += 1; continue
            k = ''.join([('B' if le(g, B) else ''), ('cB' if any(le(g, d) for d in cB) else ''),
                         ('cV' if any(le(g, d) for d in cV) else '')]) or 'FAIL'
            key = 'hard.%s.%s.%s' % (tag, 'path' if path else 'cut', k)
            cnt[key] += 1; hardM = True
            if len(ex) < 6: ex.append((key, mstr(M), Y.tstr(u), Y.tstr(g)))
    if hardM: cnt['matrices with a hard component.' + tag] += 1
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names: sets = [f for f in sets if f.split('/')[-1][:-4] in names]
    else: sets = [f for f in sets if os.path.getsize(f) < 100e6]
    tot = collections.Counter(); exs = []
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=200):
                tot.update(c)
                if len(exs) < 400: exs.extend(e)
            print(f.split('/')[-1], len(data), json.dumps(dict(tot)), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    out = os.environ.get('OUT')
    if out: json.dump(exs, open(out, 'w'), indent=0)
    for e in exs[:40]: print('EX', e)
