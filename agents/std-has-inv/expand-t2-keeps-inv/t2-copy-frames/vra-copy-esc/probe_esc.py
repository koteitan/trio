"""vra-copy-esc: the cases of `T2VRACopyEsc2` (V3T2SmallV3U2.lean), classified.
t = 2 matrices below SRO, n = 2, 3, N = M[n], P = M[n-1], V = v_P(r), V' = v_N(r+L), f = shf V V', sigma = sh V V'.
Case: a rewriting frame (k = i + L, c) of N with i >= r, hi(y) != 0; a level u of k in N (v_N(k) or a path level),
u <= v_N(k); a component g of s (the subscript of o_N(c)) at u.
  level class:  A = u is f(u') for a level u' >= V of i in P;  B = u is a level of i in P;  C = neither
                (A is tested first), with "<=V" or ">V".
  column     :  g = guarded copy (v_N(k) = f(v_P(i)) and the frame is the image), u = unguarded (frame unchanged)
  bounds of g:  1 = g <= Omega_s, 2 = g <= the state B, 3 = g <= a component of v_N(k) at u
  origin of g:  sh = sigma of a component of the source subscript at u' (or at u), same = a component of the source
                subscript at u, Vp = a component of V' at u, other
`T2VRACopyEsc2` says: bounds 1, 2, 3 all false  ==>  class B and u <= V.
Usage: CAP=4000 NP=2 nice -n 15 python3 probe_esc.py SET.pkl ..."""
import sys, json, collections, os, random
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, comps, split, succ
from vracopy import sh, shf, frames
import trio, ytosk_eval as Y
from pv2 import load
T = Y.tstr


def measure(matrix):
    M = list(matrix); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None: return cnt, ex
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        fN, pN = frames(CN); fP, pP = frames(CP)
        V = CP.v(r); V2 = CN.v(r + L)
        for (k, c, B, s, y) in fN:
            i = k - L
            if i < r or i >= len(P): continue
            if split(y, (succ(s), Z, Z))[0] == Z: continue
            a = CN.v(k); aP = CP.v(i)
            guard = a != aP or any(CN.o(d + L) != CP.o(d) for d in CP.CL(i))
            UP = pP[i] | {aP}
            sP = CP.o(c - L)[0] if c - L < len(P) else None
            for u in pN[k] | {a}:
                if lt(a, u): continue
                pre = [u2 for u2 in UP if le(V, u2) and shf(V, V2, u2) == u]
                lv = ('A' if pre else ('B' if u in UP else 'C')) + ('<=V' if le(u, V) else '>V')
                ds = comps(u, a)
                for g in comps(u, s):
                    d1 = le(g, (s, Z, Z)); d2 = le(g, B); d3 = any(le(g, d) for d in ds)
                    if sP is None: org = 'nosrc'
                    elif guard and any(g == sh(V, V2, g0) for u2 in (pre or [u]) for g0 in comps(u2, sP)): org = 'sh'
                    elif not guard and any(g == g0 for g0 in comps(u, sP)): org = 'same'
                    elif g in comps(u, V2): org = 'Vp'
                    else: org = 'other'
                    key = '%s %s %s %s' % (lv, 'g' if guard else 'u', org,
                                           ''.join(str(j + 1) for j, b in enumerate((d1, d2, d3)) if b) or 'ESC')
                    cnt[key] += 1
                    if not (d1 or d2 or d3):
                        cnt['Esc2.cases'] += 1
                        if not (u in UP and le(u, V)):
                            cnt['Esc2.failures'] += 1
                        if key not in ex or len(M) < len(ex[key]['matrix']):
                            ex[key] = dict(matrix=M, n=n, i=i, c=c, u=T(u), V=T(V), V2=T(V2), a=T(a), s=T(s),
                                           B=T(B), g=T(g))
    return cnt, ex


if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '0'))
    sets = [f for f in json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
            if f.split('/')[-1] in sys.argv[1:]]
    tot = collections.Counter(); exs = {}
    with Pool(int(os.environ.get('NP', '2'))) as pool:
        for f in sets:
            data = [m for m in load(f) if len(m) > 1 and m[-1][2] != 0]
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v['matrix']) < len(exs[k]['matrix']): exs[k] = v
            print(f.split('/')[-1], len(data), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str))
