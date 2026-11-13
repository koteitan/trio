"""KAG2 first field as a pure term statement (2026-11-13):
  V <= a, V < V', u <= V  =>  for all d in comps u a: d <= psi(shf V V' a, 0) or exists d' in comps u (shf V V' a), d <= d'.
Enumerates small standard terms (isOT as in OT.lean)."""
import sys, itertools
sys.path.insert(0, '/home/koteitan/proofs/trio/tools')
from lhd_exact import lt, le, Z, comps
import ytosk_eval as Y
sys.path.insert(0, '/home/koteitan/proofs/trio/tools')
from probe_fdsh import sh, shf
def isOT(t):
    if t == Z: return True
    a, b, c = t
    if not (isOT(a) and isOT(b) and isOT(c)): return False
    if c != Z and not le((c[0], c[1], Z), (a, b, Z)): return False
    return all(lt(g, b) for g in comps(a, b))
def summ(t):
    out = []
    while t != Z:
        out.append((t[0], t[1])); t = t[2]
    return out
def size(t): return 0 if t == Z else 1 + size(t[0]) + size(t[1]) + size(t[2])
terms = {0: [Z]}
allt = [Z]
N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
for n in range(1, N + 1):
    out = []
    for i in range(n):
        for j in range(n - i):
            k = n - 1 - i - j
            for a in terms[i]:
                for b in terms[j]:
                    for c in terms[k]:
                        t = (a, b, c)
                        if isOT(t): out.append(t)
    terms[n] = out; allt += out
print('terms', len(allt), file=sys.stderr)
bad = 0; tot = 0; ex = None
PREFIX = len(sys.argv) > 2 and sys.argv[2] == 'prefix'
for V in allt:
    DOM = len(sys.argv) > 2 and sys.argv[2] == 'dom'
    cand = [V2 for V2 in allt if summ(V2)[:len(summ(V))] == summ(V) and V2 != V] if PREFIX else allt
    for V2 in cand:
        if not isOT(V2) or not lt(V, V2): continue
        for a in allt:
            if not le(V, a): continue
            fa = shf(V, V2, a)
            if DOM and not all(any(le(g, g2) for g2 in comps(u0, V2)) for u0 in [Z] for g in comps(u0, V)): pass
            if not isOT(fa): continue
            for u in allt:
                if not le(u, V): continue
                ca = comps(u, a)
                if not ca: continue
                cf = comps(u, fa)
                tot += 1
                for d in ca:
                    if le(d, (fa, Z, Z)) or any(le(d, d2) for d2 in cf): continue
                    bad += 1
                    if ex is None or size(a) + size(V2) < size(ex[2]) + size(ex[1]): ex = (V, V2, a, u, d)
                    break
print('tested', tot, 'bad', bad)
if ex: print('EX V=%s V2=%s a=%s u=%s d=%s' % tuple(Y.tstr(t) for t in ex))
