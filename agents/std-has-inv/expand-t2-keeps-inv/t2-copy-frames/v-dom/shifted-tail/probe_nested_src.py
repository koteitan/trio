"""Where the nested subscripts of s - V come from (2026-11-18; frames as in std-has-inv/probe_nestedkeep.py).
At the copy frames where VDomNested is read (guarded column i of P = M[n-1] with V < a = v(i), counted child c,
s = v_P(c) > V, the trigger after the shift, nonzero high part): nestedSubs V n (s - V) as in Lean (for
psi(s', y) + c', if V < s' then s', the nested subscripts of y and of s' - V; always those of c').
Counts the frames, the frames with a nested subscript, the nested subscripts, and for each one t:
  head:  lev(t - V) > V (high) or <= V (low, the premise of NestedKeepLow);
  value: t = v_P(j) for a column j of P, and whether j is guarded (r is a row-1 ancestor of j), or t is no value.
usage: nice -n 15 python3 probe_nested_src.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, split, succ
from vracopy import sh, shf
import probe_t2vra_esc as E
import trio
from multiprocessing import Pool
import ytosk_eval as Y
def subs_above(t, V):
    out = []
    while t:
        a_, b_, c_ = t
        if lt(V, a_): out.append(a_); out += subs_above(b_, V); out += subs_above(Y.sub(a_, V), V)
        t = c_
    return out
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
T = Y.tstr
def measure(M):
    M = [list(c) for c in M]; cnt = collections.Counter(); ex = {}
    x = len(M) - 1
    if x < 1 or M[x][2] == 0 or not [tuple(c) for c in M] < [tuple(c) for c in SRO]: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None: return cnt, ex
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        V = CP.v(r); V2 = CN.v(r + L)
        vals = collections.defaultdict(list)
        for j in range(len(P)): vals[CP.v(j)].append(j)
        for i in range(r, len(P)):
            if not E.le1(CP, r, i): continue
            cl = CP.CL(i); a = CP.v(i); fa = shf(V, V2, a)
            if not lt(V, a): continue
            for idx, c in enumerate(cl):
                B = CP.pre(i, cl[:idx]); sB = sh(V, V2, B)
                s = CP.o(c)[0]
                if not lt(V, s): continue
                cy = sh(V, V2, CP.o(c)); s3, y3, _ = cy
                trig = lt(sB, y3) and lt((fa, Z, Z), (s3, y3, Z))
                hi = split(y3, (succ(s3), Z, Z))[0] != Z
                if not (trig and hi): continue
                cnt['frames'] += 1
                ts = subs_above(Y.sub(s, V), V)
                if ts: cnt['frames with a nested subscript'] += 1
                for t in ts:
                    cnt['nested subscripts'] += 1
                    Tt = Y.sub(t, V)
                    head = 'high' if (Tt and lt(V, Tt[0])) else 'low'
                    js = vals.get(t, [])
                    if not js: src = 'no column value'
                    elif any(E.le1(CP, r, j) for j in js): src = 'value of a guarded column'
                    else: src = 'value of an unguarded column only'
                    key = 'nested: head %s, %s' % (head, src)
                    cnt[key] += 1
                    if key not in ex or len(M) < ex[key][0]:
                        ex[key] = (len(M), ms(M), n, i, c, 'V=' + T(V), 's=' + T(s), 't=' + T(t))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for k, v in e.items():
                if k not in best or v[0] < best[k][0]: best[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, v)
