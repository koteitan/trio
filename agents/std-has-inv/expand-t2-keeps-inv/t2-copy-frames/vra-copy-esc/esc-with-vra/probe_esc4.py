"""esc-with-vra: the cases of `T2VRACopyEsc4` (V3ACpFEsc4.lean).  Frames and levels as ../probe_esc.py.
For each (frame, level u of the copy column in N, u <= v_N(k)) with at least one component of s at u:
  concl1 : u is a level of i in P, and u <= V if the column is guarded          (first disjunct)
  concl2 : the column is guarded and u = f(u') for a level u' > V of i in P     (second disjunct)
  open   : neither; then the premise has to be refuted (no component escapes the three bounds).
           split by guarded/unguarded and by: u = V' (= f(V)); u = f(u') for a level u' >= V of i in P; other.
'esc' counts the components that escape the three bounds (the premise of the residual).
The pairs with u = V' are split by a = v_P(i) = V or a > V.  'V-not-a-level' marks those where V is not a level of i in P
(the third case of `T2VRACopyLev3` asks that V is one).
'nocomp ...': the same classification of the pairs (frame, level) without a component of s at the level.
Usage: CAP=600 NP=2 nice -n 15 python3 probe_esc4.py SET.pkl ..."""
import sys, json, collections, os, random
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, comps, split, succ
from vracopy import sh, shf, frames
import probe_t2vrak as K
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
            a = CN.v(k)
            guard = K.le1(CP, r, i)
            UP = pP[i] | {CP.v(i)}
            for u in pN[k] | {a}:
                if lt(a, u): continue
                cs = comps(u, s)
                if not cs:
                    # the pure statement about levels, also at the levels without a component of s
                    if u in UP and (not guard or le(u, V)): cnt['nocomp concl1'] += 1
                    elif guard and any(lt(V, u2) and shf(V, V2, u2) == u for u2 in UP): cnt['nocomp concl2'] += 1
                    elif guard and u == V2: cnt["nocomp guarded u = V'" + (' a=V' if CP.v(i) == V else ' a>V') + ('' if V in UP else ' V-not-a-level')] += 1
                    else:
                        cnt['nocomp other'] += 1
                        if 'nocomp other' not in ex or len(M) < len(ex['nocomp other']['matrix']):
                            ex['nocomp other'] = dict(matrix=M, n=n, i=i, c=c, u=T(u), V=T(V), V2=T(V2), a=T(a), guard=guard)
                    continue
                ds = comps(u, a)
                esc = sum(1 for g in cs if not (le(g, (s, Z, Z)) or le(g, B) or any(le(g, d) for d in ds)))
                cnt['esc'] += esc
                g_ = 'guarded' if guard else 'unguarded'
                if u in UP and (not guard or le(u, V)): key = 'concl1 ' + g_
                elif guard and any(lt(V, u2) and shf(V, V2, u2) == u for u2 in UP): key = 'concl2 guarded'
                else:
                    if u == V2: w = "u = V'" + (' a=V' if CP.v(i) == V else ' a>V') + ('' if V in UP else ' V-not-a-level')
                    elif any(le(V, u2) and shf(V, V2, u2) == u for u2 in UP): w = "u = f(u')"
                    else: w = 'other'
                    key = 'open %s %s' % (g_, w)
                    if key not in ex or len(M) < len(ex[key]['matrix']):
                        ex[key] = dict(matrix=M, n=n, i=i, c=c, u=T(u), V=T(V), V2=T(V2), a=T(a))
                cnt[key + ' (frame, level)'] += 1; cnt[key + ' comps'] += len(cs)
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
    print('FINAL')
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str)[:900])
