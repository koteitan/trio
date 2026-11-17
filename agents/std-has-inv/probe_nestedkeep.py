"""NestedKeepLow (V3VDomNested.lean) on the grafted family (2026-11-17); a copy of probe_vdu_shape.py.
nestedSubs as in Lean: for psi(s, y) + c, if V < s then s, nestedSubs y, nestedSubs (s - V); always nestedSubs c.
At the used frames with V < a, for every nested t of s - V with lev(t - V) <= V (the low ones):
is keep(V', sh(t - V)) a prefix of keep(V', sh(a - V))? Counts the low nested subscripts and the failures.
Old docstring: The shape of s at the frames where VDomN is read
At the used frames with V < a: does s start with a (the summands of a are a prefix of the summands of s)?
And for every subscript t > V of a summand psi_t(..) that occurs inside s - V (at any depth): is the prefix of V'
kept in add V' (sh(t - V)) contained in the prefix kept in f(a)?
Old docstring: Where the components read by VDomN come from
At the used frames with V < a: P_s = the summands of V' kept in f(s) = add V' (sh(s - V)), P_a the same for f(a).
Counts g in comps(u, P_s) (in P_a or not) and the other g (only inside sh(s - V)), and whether these are in comps(u, f a).
Old docstring: Which alternative of VDomN holds, on the grafted family (2026-11-17); a copy of probe_vdu_need.py.
At the used frames, for g in comps(u, V') that is in comps(u, f(s)): the first that holds of
  a = V,  g in comps(u, f a),  g <= a component of f a,  g <= Omega_{f s},  g <= sh B,  g <= app (sh B) Omega_{f s}.
Old docstring:
The only user of VDomU is qVRAshK_KVRA3 (V3T2VRAK3.lean, hVpart). It reads VDomU only
  - at a copy frame that rewrites in N: cv = o(c) = psi(s, y), V < s, the trigger
    sh B < sh y and Omega_{f a} < psi(f s, sh y), and the high part of sh y is nonzero;
  - for components g of V' at u that are components of f(s) = V' + sigma(s - V)
    (the prefix of V' kept in f(s), and the summands of V' met inside sigma(s - V));
and it needs only
  NEED: g <= Omega_{f s}  or  g <= sh B  or  g <= app (sh B) Omega_{f s}  or  g <= a component of f(a) at u.
Frames, levels and helpers as in probe_vdu_graft.py.  Counts:
  components            every (frame, level, g in comps u V') as in probe_vdu_graft
  WEAK fails            g fails NEED (the weak VDomU) at any frame
  ... at a used frame   the frame rewrites with nonzero high part and V < s
  NEED fails            ... and g is a component of f(s) at u: these are the instances the user reads
usage: nice -n 15 python3 probe_vdu_need.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, comps, split, succ
from vracopy import sh, shf, frames
import probe_t2vra_esc as E
import trio
from multiprocessing import Pool
import ytosk_eval as Y
def summ(t):
    out = []
    while t:
        out.append((t[0], t[1], Z)); t = t[2]
    return out
def unsumm(L):
    t = Z
    for a_, b_, _ in reversed(L): t = (a_, b_, t)
    return t
def subs_above(t, V):
    out = []
    while t:
        a_, b_, c_ = t
        if lt(V, a_): out.append(a_); out += subs_above(b_, V); out += subs_above(Y.sub(a_, V), V)
        t = c_
    return out
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def measure(M):
    M = [list(c) for c in M]; cnt = collections.Counter(); ex = None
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
        _, pP = frames(CP)
        V = CP.v(r); V2 = CN.v(r + L)
        for i in range(r, len(P)):
            if not E.le1(CP, r, i): continue
            cl = CP.CL(i); a = CP.v(i); fa = shf(V, V2, a)
            for idx, c in enumerate(cl):
                B = CP.pre(i, cl[:idx]); sB = sh(V, V2, B)
                s = CP.o(c)[0]
                used = False
                if lt(V, s):
                    fs = shf(V, V2, s)
                    cy = sh(V, V2, CP.o(c)); s3, y3, _ = cy
                    trig = lt(sB, y3) and lt((fa, Z, Z), (s3, y3, Z))
                    hi = split(y3, (succ(s3), Z, Z))[0] != Z
                    used = trig and hi
                    wb = app(sB, (fs, Z, Z))
                    if used and a != V:
                        sa, ss_ = summ(a), summ(s)
                        cnt['shape: s starts with a' if ss_[:len(sa)] == sa else 'shape: s does NOT start with a'] += 1
                        Xa0 = sh(V, V2, Y.sub(a, V)); Pa0 = summ(fa)[:len(summ(fa)) - len(summ(Xa0))]
                        bad = 0; low = 0
                        for t in subs_above(Y.sub(s, V), V):
                            T_ = Y.sub(t, V)
                            if T_ and lt(V, T_[0]): continue
                            low += 1
                            ft = shf(V, V2, t); Xt = sh(V, V2, T_)
                            Pt = summ(ft)[:len(summ(ft)) - len(summ(Xt))]
                            if Pa0[:len(Pt)] != Pt: bad += 1
                        cnt['NestedKeepLow: low nested subscripts'] += low
                        cnt['NestedKeepLow: frames with a low nested subscript'] += (low > 0)
                        cnt['NestedKeepLow: failures'] += bad
                for u in pP[i] | {a}:
                    if not le(u, V): continue
                    cfa = comps(u, fa)
                    cfs = comps(u, fs) if used else []
                    for g in comps(u, V2):
                        cnt['components'] += 1
                        if used:
                            cnt['components at a used frame'] += 1
                            if g in cfs: cnt['components at a used frame that are components of f(s)'] += 1
                        if not (used and g in cfs): continue
                        if a != V:
                            Xs = sh(V, V2, Y.sub(s, V)); Xa = sh(V, V2, Y.sub(a, V))
                            Ps = summ(fs)[:len(summ(fs)) - len(summ(Xs))]; Pa = summ(fa)[:len(summ(fa)) - len(summ(Xa))]
                            inPs = g in comps(u, unsumm(Ps)); inPa = g in comps(u, unsumm(Pa))
                            src = ('from P_s, in P_a' if inPa else 'from P_s, not in P_a') if inPs else 'not from P_s'
                            cnt['src ' + src + (', in comps u (f a)' if g in cfa else ', NOT in comps u (f a)')] += 1
                            if not inPs and ex is None: ex = (len(M), ms(M), n, i, c)
                        if a == V: k = '1 a = V'
                        elif g in cfa: k = '2 g in comps u (f a)'
                        elif any(le(g, d) for d in cfa): k = '3 g <= a component of f a'
                        elif le(g, (fs, Z, Z)): k = '4 g <= Omega_{f s}'
                        elif le(g, sB): k = '5 g <= sh B'
                        elif le(g, wb): k = '6 g <= sh B + Omega_{f s}'
                        else:
                            k = '7 NEED fails'
                            if ex is None: ex = (len(M), ms(M), n, i, c)
                        cnt['alt ' + k] += 1
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = []
    for M in batch:
        c, e = measure(M); tot.update(c)
        if e: exs.append(e)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = []
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c); best = sorted(best + e)[:3]
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for b in best: print('EX', b)
