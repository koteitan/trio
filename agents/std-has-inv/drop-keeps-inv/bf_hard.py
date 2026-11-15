"""drop-keeps-inv: brute force of the term form of HardArgI.
 a < s, psi_s(y'), psi_s(y) standard, psi_s(y') lhd psi_s(y), y' != 0, hi(y') < hi(y) (hi = part >= Om(s+1)),
 psi_a(H s y) standard (old frame, B = 0), comps a s <= Om(s)      ==>      comps a y' <= H s y'.
For each (a, s, y') with a bad component (g > H s y') every y in {hi' + Om(s+1)} + (all standard terms up to size NY)
is tried; a triple that passes all premises is a counterexample of the term form.
usage: python3 bf_hard.py NYP NS NA NY"""
import sys, collections
R = '/home/koteitan/proofs/trio'
for p in [R + '/tmp/claude/lb', R + '/tools']: sys.path.insert(0, p)
import terms as TM
import probe_dropres as D
from lhd_exact import lhd, comps, lt, le, Z
from probe_inv3_prefix import split, succ, app
isOT = TM.isOT; ts = TM.tstr; Om = D.Om; H = D.H
def hi(s, y): return split(y, Om(succ(s)))[0]
NYP, NS, NA, NY = map(int, sys.argv[1:5])
terms, allt = TM.gen(max(NYP, NS, NA, NY))
def upto(n): return [t for k in range(n + 1) for t in terms[k]]
cnt = collections.Counter(); exs = []
Ys = upto(NY)
for s in upto(NS):
    if s == Z: continue
    As = [a for a in upto(NA) if lt(a, s)]
    for a in As:
        if not all(le(d, Om(s)) for d in comps(a, s)): cnt['skip.P7'] += 1; continue
        for y1 in upto(NYP):
            if y1 == Z: continue
            Hn = H(s, y1)
            bad = [g for g in comps(a, y1) if lt(Hn, g)]
            if not bad: continue
            cnt['bad component'] += 1
            if not isOT((s, y1, Z)): cnt['bad: psi_s(y1) not OT'] += 1; continue
            h1 = hi(s, y1)
            cand = [app(h1, Om(succ(s)))] + Ys
            found = False
            for y in cand:
                if not lt(h1, hi(s, y)): continue
                if not isOT((s, y, Z)): continue
                if not isOT((a, H(s, y), Z)): cnt['y: old frame not OT'] += 1; continue
                if not lhd((s, y1, Z), (s, y, Z)): cnt['y: not lhd'] += 1; continue
                found = True; cnt['COUNTEREXAMPLE'] += 1
                if len(exs) < 10: exs.append((ts(a), ts(s), ts(y1), ts(y), ts(bad[0]), ts(Hn)))
            if not found: cnt['bad: no y passes'] += 1
for k, v in sorted(cnt.items()): print('%9d %s' % (v, k))
for e in exs: print('CEX a=%s s=%s y1=%s y=%s g=%s H=%s' % e)
