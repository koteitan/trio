"""At the low nested subscripts t of s - V (NestedKeepLow, frames as in std-has-inv/probe_nestedkeep.py), compare the
heads (2026-11-18). keep(V', X) depends only on the head of X. Counts, per low nested t:
  HeadGe   head(t - V) >= head(a - V) as summands (psi w y compared, tails dropped), or a - V = 0;
  after σ  head(sh(t - V)) >= head(sh(a - V));
  rel      t - V = a - V, t - V a summand prefix of a - V or the converse, or neither;
  keep     keep(V', sh(t - V)) a prefix of keep(V', sh(a - V)) (NestedKeepLow);
  KeepZ    keep(V', sh(t - V)) = 0, split by whether the head of a - V is above V (then keep(V', sh(a - V)) = 0);
  and whether V = 0.
usage: nice -n 15 python3 probe_nested_head.py FAMILY.pkl [NPROC]"""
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
T = Y.tstr
def summ(t):
    out = []
    while t:
        out.append((t[0], t[1], Z)); t = t[2]
    return out
def subs_above(t, V):
    out = []
    while t:
        a_, b_, c_ = t
        if lt(V, a_): out.append(a_); out += subs_above(b_, V); out += subs_above(Y.sub(a_, V), V)
        t = c_
    return out
def head(X): return (X[0], X[1], Z) if X else Z
def keepP(Vp, X):
    out = []
    h = head(X)
    for q in summ(Vp):
        if X and lt(q, h): break
        out.append(q)
    return out
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep_ex(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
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
        for i in range(r, len(P)):
            if not E.le1(CP, r, i): continue
            cl = CP.CL(i); a = CP.v(i); fa = shf(V, V2, a)
            if not lt(V, a): continue
            for idx, c in enumerate(cl):
                B = CP.pre(i, cl[:idx]); sB = sh(V, V2, B)
                s = CP.o(c)[0]
                if not lt(V, s): continue
                s3, y3, _ = sh(V, V2, CP.o(c))
                if not (lt(sB, y3) and lt((fa, Z, Z), (s3, y3, Z)) and split(y3, (succ(s3), Z, Z))[0] != Z): continue
                Ta = Y.sub(a, V); STa = sh(V, V2, Ta)
                for t in subs_above(Y.sub(s, V), V):
                    Tt = Y.sub(t, V)
                    if Tt and lt(V, Tt[0]): continue
                    cnt['low nested'] += 1
                    info = (len(M), ms(M), n, i, c, 'V=' + T(V), 'a=' + T(a), 's=' + T(s), 't=' + T(t))
                    hg = (not Ta) or (not lt(head(Tt), head(Ta)))
                    cnt['HeadGe ' + ('holds' if hg else 'FAILS')] += 1
                    if not hg: keep_ex(ex, 'HeadGe fails', info)
                    STt = sh(V, V2, Tt)
                    hg2 = (not STa) or (not lt(head(STt), head(STa)))
                    cnt['after sigma ' + ('holds' if hg2 else 'FAILS')] += 1
                    st, sa = summ(Tt), summ(Ta)
                    rel = 'equal' if Tt == Ta else ('t-V prefix of a-V' if sa[:len(st)] == st else ('a-V prefix of t-V' if st[:len(sa)] == sa else 'neither'))
                    cnt['rel ' + rel] += 1
                    keep_ex(ex, 'rel ' + rel, info)
                    kt, ka = keepP(V2, STt), keepP(V2, STa)
                    ok = ka[:len(kt)] == kt
                    cnt['keep ' + ('prefix' if ok else 'NOT prefix')] += 1
                    hh = 'a - V high head' if (Ta and lt(V, Ta[0])) else 'a - V low head or 0'
                    kz = 'keep(V\', sh(t - V)) = 0' if not kt else 'keep(V\', sh(t - V)) != 0'
                    cnt['KeepZ %s; %s' % (kz, hh)] += 1
                    cnt['V = 0' if V == Z else 'V != 0'] += 1
                    keep_ex(ex, 'KeepZ %s; %s' % (kz, hh), info + ('V\'=' + T(V2),))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for k, v in e.items(): keep_ex(exs, k, v)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for k, v in e.items(): keep_ex(best, k, v)
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, v)
