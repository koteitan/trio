"""VDomU without the Lv alternative, as a pure term statement (2026-11-13):
  u <= V <= a, V < V'  =>  for all g in comps u V': g <= psi(shf V V' a, 0) or exists d in comps u (shf V V' a), g <= d.
Optional argv[2] == 'prefix': V' has V as a summand-prefix."""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/tools')
from lhd_exact import lt, le, Z, comps
import ytosk_eval as Y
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
terms = {0: [Z]}; allt = [Z]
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
PREFIX = len(sys.argv) > 2 and sys.argv[2] in ('prefix', 'prefix2')
PREFIX2 = len(sys.argv) > 2 and sys.argv[2] == 'prefix2'
bad = 0; tot = 0; ex = None
for V in allt:
    for V2 in allt:
        if not lt(V, V2): continue
        if PREFIX and summ(V2)[:len(summ(V))] != summ(V): continue
        for a in allt:
            if not le(V, a): continue
            if PREFIX2 and summ(a)[:len(summ(V))] != summ(V): continue
            fa = shf(V, V2, a)
            if not isOT(fa): continue
            for u in allt:
                if not le(u, V): continue
                c2 = comps(u, V2)
                if not c2: continue
                cf = comps(u, fa); tot += 1
                for g in c2:
                    if le(g, (fa, Z, Z)) or any(le(g, d) for d in cf): continue
                    bad += 1
                    if ex is None or size(V2) + size(a) < size(ex[1]) + size(ex[2]): ex = (V, V2, a, u, g)
                    break
print('tested', tot, 'bad', bad)
if ex: print('EX V=%s V2=%s a=%s u=%s g=%s' % tuple(Y.tstr(t) for t in ex))
