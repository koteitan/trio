"""qn-dom-f / vra-qn-dom: the route through the standard form of the ancestors (2026-11-15, agent QN).

qn configuration as in qn1.py; vq = v_M(q), Y = B + Omega_{vq} (the argument of o_M(r)).
Path: k_0 = r, k_{i+1} = P_0(k_i) while the frame (k_{i+1}, k_i) rewrites.  Path levels v(k_i), i >= 1; u_0 = the lowest one (V if none).
Measured:
  V1   v_M(q) = V + omega(W0 + 1)
  K0   o_M(q) = Omega_{vq}, o_M(r) = psi_V(Y)
  K1   every path ancestor k_i has o(k_i) = psi_{v(k_i)}(Y) and v(k_i) <= V
  K    for every level u in LevAt M r (u <= V) and every h in comps(u, vq): h < Y
  T3   for every cut u <= V and every g in comps(u, omega(W0)): (g <= Omega_{vq}) -> (g <= Omega_{s'})
  T4   for every cut u <= V and every g in comps(u, omega(W0)): g in comps(u, vq) or g + 1 in comps(u, vq)
  KS   for every level u in LevAt and every g in comps(u, s') not in comps(u, V): g < Y
  corner : g in comps(u, s') at a level of LevAt, not in comps(u, V), with not g <= B and B != 0 (then g = B + g', g' != 0)
           corner.cV = it is below a component of V at u;  corner.Om = it is <= Omega_{s'};  corner.FAIL = neither
  low  : Lc != [], a cut u < u_0, g in comps(u, s') not in comps(u, V), g != 0, not g <= B:
           low.cB / low.cV / low.FAIL  (the disjuncts of T2SeedQNDomF that remain)
  lowcut frames: frames with Lc != [] that have a cut below u_0
usage: CAP=6000 OUT=x.json python3 qn3.py SETNAME...   (no names: all sets below 100 MB)"""
import sys, json, collections, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qn2 import *

def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))

def measure(matrix):
    M = [tuple(c) for c in matrix]; cnt = collections.Counter(); ex = []
    Q = qn(M)
    if Q is None: return cnt, ex
    C, r, q, V, S, B, vq, W0 = Q['C'], Q['r'], Q['q'], Q['V'], Q['S'], Q['B'], Q['vq'], Q['W0']
    def note(key, ok, info=''):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and len(ex) < 6: ex.append((key, mstr(M), info))
    OmS = (S, Z, Z); OmQ = (vq, Z, Z); Yr = app(B, OmQ)
    tag = 'Lc' if Q['Lc'] else 'noLc'
    cnt['frames.' + tag] += 1
    om = Y.omega(W0)
    note('V1', vq == Y.add(V, Y.omega(app(W0, ONE))))
    note('K0', C.o(q) == OmQ and C.o(r) == (V, Yr, Z))
    # the path
    path = []; k = r
    while True:
        p = C.e.par(0, k)
        if p is None: break
        cl = C.CL(p)
        if k not in cl: break
        idx = cl.index(k)
        s, y, _ = C.o(k)
        Bp = C.pre(p, cl[:idx])
        if not (lt(Bp, y) and lt((C.v(p), Z, Z), (s, y, Z))): break
        path.append(p); k = p
    plev = set(C.v(p) for p in path)
    note('path = frames()', plev | {V} == Q['lev'] | {V}, '')
    for p in path:
        note('K1', C.o(p) == (C.v(p), Yr, Z) and not lt(V, C.v(p)))
    u0 = V
    for u in plev:
        if lt(u, u0): u0 = u
    for u in Q['lev']:
        for h in comps(u, vq): note('K', lt(h, Yr), Y.tstr(u))
        cV = comps(u, V)
        for g in comps(u, S):
            if g in cV: continue
            note('KS', lt(g, Yr), Y.tstr(u))
            if B != Z and not le(g, B):
                k_ = 'Om' if le(g, OmS) else ('cV' if any(le(g, d) for d in cV) else 'FAIL')
                cnt['corner.%s' % k_] += 1
                if len(ex) < 6: ex.append(('corner.' + k_, mstr(M), Y.tstr(u) + ' g=' + Y.tstr(g)))
    for u in Q['cuts']:
        cq = comps(u, vq)
        for g in comps(u, om):
            if le(g, OmQ): note('T3', le(g, OmS))
            note('T4', g in cq or app(g, ONE) in cq)
    if Q['Lc']:
        low = [u for u in Q['cuts'] if lt(u, u0)]
        if low: cnt['lowcut frames'] += 1
        hard = False
        for u in low:
            cV = comps(u, V); cB = comps(u, B)
            for g in comps(u, S):
                if g in cV or g == Z or le(g, B): continue
                k_ = ''.join([('cB' if any(le(g, d) for d in cB) else ''), ('cV' if any(le(g, d) for d in cV) else '')]) or 'FAIL'
                cnt['low.' + k_] += 1; hard = True
                if len(ex) < 6: ex.append(('low.' + k_, mstr(M), Y.tstr(u) + ' g=' + Y.tstr(g)))
        if hard: cnt['frames with a low hard component'] += 1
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
