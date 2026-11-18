"""Why keep(V', sigma(t - V)) = 0 at the low nested subscripts t of s - V (KeepZ; 2026-11-18).
At the frames of probe_nested_keepz.py (all low nested t had V = 0 there). With V = 0, sh leaves a summand psi_0(w)
unchanged, so KeepZ says head(V') < head(t) where both heads have subscript 0. Counts, per low nested t:
  hV'    the head of V' (subscript 0 or not), V' a single summand or not;
  cmp    head(V') < head(t);
  P1x    whether the row-1 parent of x in M is r;
  src    the columns k of P with v_P(k) = t: none, k < r, k >= r guarded (row-1 descendant of r), k >= r not guarded;
         and whether some such k is a row-1 ancestor of c in P;
  row    the rows of x and r in M.
With a third argument 'skiproot' the matrices with x = (1,1,1) and M[r] = (0,0,0) are skipped (to test that the low
nested subscripts occur only there).
A fourth argument K keeps every K-th matrix only.
usage: nice -n 15 python3 probe_keepz_shape.py FAMILY.pkl [NPROC] [skiproot|all] [K]"""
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
SKIP_ROOT = len(sys.argv) > 3 and sys.argv[3] == 'skiproot'
def measure(M):
    M = [list(c) for c in M]; cnt = collections.Counter(); ex = {}
    x = len(M) - 1
    if x < 1 or M[x][2] == 0 or not [tuple(c) for c in M] < [tuple(c) for c in SRO]: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None: return cnt, ex
    if SKIP_ROOT and tuple(M[x]) == (1, 1, 1) and tuple(M[r]) == (0, 0, 0): return cnt, ex
    cnt['scanned'] += 1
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
                    info = (len(M), ms(M), n, i, c, 'V=' + T(V), "V'=" + T(V2), 'a=' + T(a), 's=' + T(s), 't=' + T(t))
                    cnt['V = 0' if V == Z else 'V != 0'] += 1
                    hV = head(V2)
                    k1 = "hV' subscript 0" if hV and hV[0] == Z else "hV' subscript != 0"
                    k2 = "V' single" if V2 == hV else "V' several summands"
                    cnt['%s, %s' % (k1, k2)] += 1
                    keep_ex(ex, '%s, %s' % (k1, k2), info)
                    ok = lt(hV, head(Tt))
                    cnt['cmp ' + ('head(V\') < head(t - V)' if ok else 'NOT head(V\') < head(t - V)')] += 1
                    if not ok: keep_ex(ex, 'cmp fails', info)
                    p1x = C.e.par(1, x)
                    cnt['P1x ' + ('= r' if p1x == r else '!= r')] += 1
                    keep_ex(ex, 'P1x ' + ('= r' if p1x == r else '!= r'), info)
                    ks = [k for k in range(len(P)) if CP.v(k) == t]
                    if not ks: src = 'none'
                    else:
                        kinds = set()
                        for k in ks:
                            if k < r: kinds.add('k < r')
                            elif E.le1(CP, r, k): kinds.add('k >= r guarded')
                            else: kinds.add('k >= r unguarded')
                        src = ', '.join(sorted(kinds))
                    anc = any(E.le1(CP, k, c) for k in ks)
                    cnt['src %s; ancestor of c: %s' % (src, anc)] += 1
                    keep_ex(ex, 'src %s; ancestor of c: %s' % (src, anc), info + (str(ks),))
                    cnt['rows x=%s r=%s' % (tuple(M[x]), tuple(M[r]))] += 1
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for k, v in e.items(): keep_ex(exs, k, v)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    if len(sys.argv) > 4: data = data[::int(sys.argv[4])]
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for k, v in e.items(): keep_ex(best, k, v)
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, v)
