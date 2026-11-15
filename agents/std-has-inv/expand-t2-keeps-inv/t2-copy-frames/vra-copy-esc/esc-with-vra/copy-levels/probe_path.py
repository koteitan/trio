"""copy-levels: the two residuals of `t2VRACopyLev3_of_rt` (V3ACpFLevPath.lean).  t = 2 matrices below SRO, n = 2, 3,
N = M[n], P = M[n-1], V = v_P(r), V' = v_N(r+L).
  ung  : unguarded columns i >= r of P (r is not a row-1 ancestor of i): is v_P(i) < V'?  Split by
         v_P(i) <= V or not, and by 'bg': i has a guarded ancestor k >= r along the counted children.
         ung.fail: v_P(i) >= V'  (so "v_P(i) < V' at the unguarded columns" is false).
  ua   : pairs (frame of an unguarded copy column i + L of N with a trigger and a nonzero high part, level u of i + L,
         u <= v_N(i+L)) with u = f(v_P(k)) for a guarded k >= r whose value v_P(k) is a path level of i in P (the
         premises of `T2VRACopyLevU`); ua.fail: u is not a level of i in P.
  uac  : the pairs of 'ua' where k is above i along rewriting frames of P (what `pathLv_copy` gives).
  root : pairs (frame of a copy column i + L of N with a trigger and a nonzero high part, path level u of r + L in N)
         with u a level of i + L, u <= v_N(i+L), and every level of r in P a level of i in P (the premises of
         `T2VRACopyLevRt`); classified by the three cases of `T2VRACopyLev3`; root.other: none of them.
         'root u = V', "root guarded u = V'": the pairs where the statement is immediate; 'root rest': the others
         (the premises of `T2VRACopyLevRt2`), 'root rest fail': not in the case 1; 'root rest lev r': u is a level
         of r in P; 'root rest v_N(i+L) <= V': the value of the copy column is at most V.
  all  : all pairs (frame, level of i + L, u <= v_N(i+L)) of `T2VRACopyLev3`, for comparison.
Usage: CAP=600 NP=2 nice -n 15 python3 probe_path.py SET.pkl ..."""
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
        guard = [i >= r and K.le1(CP, r, i) for i in range(len(P))]
        gv = set(CP.v(k) for k in range(r, len(P)) if guard[k])
        EP = set((k, c) for (k, c, B, s, y) in fP)
        cpar = {}
        for k in range(len(P)):
            for c in CP.CL(k): cpar[c] = k
        for i in range(r, len(P)):
            if guard[i]: continue
            k = i; bg = False
            while k in cpar and cpar[k] >= r:
                k = cpar[k]
                if guard[k]: bg = True; break
            a = CP.v(i)
            key = 'ung' + (' bg' if bg else '')
            cnt[key + ' columns'] += 1
            cnt[key + (' v <= V' if le(a, V) else ' v > V')] += 1
            if not lt(a, V2):
                cnt[key + ' fail'] += 1
                if 'ung fail' not in ex or len(M) < len(ex['ung fail']['matrix']):
                    ex['ung fail'] = dict(matrix=M, n=n, i=i, a=T(a), V=T(V), V2=T(V2), bg=bg)
        for (k, c, B, s, y) in fN:
            i = k - L
            if i < r or i >= len(P): continue
            if split(y, (succ(s), Z, Z))[0] == Z: continue
            a = CN.v(k)
            UP = pP[i] | {CP.v(i)}
            trans = (pP[r] | {V}) <= UP
            fk = set() if guard[i] else set(shf(V, V2, w) for w in gv & pP[i])
            fc = set()
            if not guard[i]:
                j = i
                while j in cpar and cpar[j] >= r and (cpar[j], j) in EP:
                    j = cpar[j]
                    if guard[j]: fc.add(shf(V, V2, CP.v(j)))
            for u in pN[k] | {a}:
                if lt(a, u): continue
                cnt['all pairs'] += 1
                if u in fc: cnt['uac pairs'] += 1
                if u in fk:
                    cnt['ua pairs'] += 1
                    if u not in UP:
                        cnt['ua fail'] += 1
                        if 'ua fail' not in ex or len(M) < len(ex['ua fail']['matrix']):
                            ex['ua fail'] = dict(matrix=M, n=n, i=i, c=c, u=T(u), V=T(V), V2=T(V2), a=T(a))
                if not (u in pN[r + L] and trans): continue
                if u in UP and (not guard[i] or le(u, V)): w = 'case 1'
                elif guard[i] and any(lt(V, u2) and shf(V, V2, u2) == u for u2 in UP): w = 'case 2'
                elif guard[i] and u == V2 and V in UP: w = 'case 3'
                else:
                    w = 'other'
                    if 'root other' not in ex or len(M) < len(ex['root other']['matrix']):
                        ex['root other'] = dict(matrix=M, n=n, i=i, c=c, u=T(u), V=T(V), V2=T(V2), a=T(a))
                cnt['root pairs'] += 1; cnt['root ' + w] += 1
                if u == V: cnt['root u = V'] += 1
                elif guard[i] and u == V2: cnt["root guarded u = V'"] += 1
                else:
                    cnt['root rest'] += 1
                    cnt['root rest ' + ('guarded' if guard[i] else 'unguarded')] += 1
                    if u in (pP[r] | {V}): cnt['root rest lev r'] += 1
                    if le(a, V): cnt['root rest v_N(i+L) <= V'] += 1
                    if not (u in UP and (not guard[i] or le(u, V))):
                        cnt['root rest fail'] += 1
                        if 'root rest fail' not in ex or len(M) < len(ex['root rest fail']['matrix']):
                            ex['root rest fail'] = dict(matrix=M, n=n, i=i, c=c, u=T(u), V=T(V), V2=T(V2), a=T(a))
                cnt['root ' + ('guarded' if guard[i] else 'unguarded')] += 1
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
            print(f.split('/')[-1], json.dumps(dict(sorted(tot.items()))), flush=True)
    print('FINAL')
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str)[:900])
