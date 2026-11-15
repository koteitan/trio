"""esc-with-vra: brute-force test of the transport of QVRAt at a level above V, for terms alone.
Tuple (V, V', a, B, s, y, u'): standard terms, V < V', V <= a, V < s, the trigger B < y and Omega_a < psi_s(y), the high
part of y (above Omega_{s+1}) nonzero, V <= u' <= a.  f = shf V V', sigma = sh V V'.
  hyp : every g in comps u' s is <= Omega_s, <= B, or <= a component of a at u'.
  con : every g' in comps (f u') (f s) is <= Omega_{f s}, <= sigma B, or <= a component of f(a) at f(u').
Counts the tuples with hyp, and among them the failures of con, split by u' = V or u' > V.
Usage: nice -n 15 python3 term_high.py N_SAMPLES SEED"""
import sys, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude/lb')
from terms import *
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
def shf(V, V2, s): return Y.add(V2, sh(V, V2, Y.sub(s, V)))
def split(x, t):
    if not x: return (Z, Z)
    if lt((x[0], x[1], Z), t): return (Z, x)
    r = split(x[2], t)
    return ((x[0], x[1], r[0]), r[1])
def subterms(t, acc):
    if t and t not in acc:
        acc.add(t); subterms(t[0], acc); subterms(t[1], acc); subterms(t[2], acc)
    return acc
def main():
    n = int(sys.argv[1]); random.seed(int(sys.argv[2]))
    terms, allt = gen(6)
    small = [t for k in range(0, 5) for t in terms[k]]
    mid = [t for k in range(0, 7) for t in terms[k]]
    cnt = {}; ex = {}
    def bump(k): cnt[k] = cnt.get(k, 0) + 1
    for _ in range(n):
        V = random.choice(small)
        W = random.choice(small)
        if W == Z: continue
        V2 = Y.add(V, W) if random.random() < 0.7 else random.choice(mid)
        if not (isOT(V2) and lt(V, V2)): continue
        X = random.choice(small)
        a = Y.add(V, X) if random.random() < 0.7 else random.choice(mid)
        if not (isOT(a) and le(V, a)): continue
        s = Y.add(a, random.choice(small)) if random.random() < 0.6 else random.choice(mid)
        if not (isOT(s) and lt(V, s)): continue
        y = random.choice(mid)
        if not isOT((s, y, Z)): continue
        B = random.choice(small)
        if not (lt(B, y) and lt((a, Z, Z), (s, y, Z))): continue
        if split(y, (Y.add(s, ONE), Z, Z))[0] == Z: continue
        us = {V, a} | {t for t in subterms(a, set()) | subterms(s, set()) if le(V, t) and le(t, a)}
        fa = shf(V, V2, a); fs = shf(V, V2, s); sB = sh(V, V2, B)
        if not (isOT(fa) and isOT(fs) and isOT(sB)): bump('not OT image'); continue
        for u in us:
            ca = comps(u, a)
            if not all(le(g, (s, Z, Z)) or le(g, B) or any(le(g, d) for d in ca) for g in comps(u, s)): continue
            k = 'u=V' if u == V else 'u>V'
            bump('hyp ' + k)
            fu = shf(V, V2, u); cfa = comps(fu, fa)
            bad = [g for g in comps(fu, fs) if not (le(g, (fs, Z, Z)) or le(g, sB) or any(le(g, d) for d in cfa))]
            if comps(fu, fs): bump('nonempty ' + k)
            if bad:
                bump('FAIL ' + k)
                sz = sum(size(t) for t in (V, V2, a, B, s, y, u))
                if k not in ex or sz < ex[k][0]:
                    ex[k] = (sz, dict(V=Y.tstr(V), V2=Y.tstr(V2), a=Y.tstr(a), B=Y.tstr(B), s=Y.tstr(s), y=Y.tstr(y),
                                      u=Y.tstr(u), fu=Y.tstr(fu), fa=Y.tstr(fa), fs=Y.tstr(fs), g=Y.tstr(bad[0])))
    for k in sorted(cnt): print(cnt[k], k)
    for k in sorted(ex): print('EX', k, ex[k])
main()
