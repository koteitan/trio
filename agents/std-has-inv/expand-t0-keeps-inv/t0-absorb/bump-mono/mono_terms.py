"""Brute force on terms: is one step of spArg monotone? (2026-11-15, agent T0)
  M2 (child): v, pre, singles c <= c2, all standard, psi_v(spArg(v,pre,c)) and psi_v(spArg(v,pre,c2)) standard,
              the summands of pre are >= c2 (a decreasing list of children):  spArg(v,pre,c) <= spArg(v,pre,c2) ?
  M1 (state): v, pre <= pre2, single c, all standard, both frames standard, the summands of pre and pre2 are >= c:
              spArg(v,pre,c) <= spArg(v,pre2,c) ?
Tags: T / N = the child triggers / does not (pre < y and Omega_v < psi_s(y)), old then new.
usage: python3 mono_terms.py NC NV NP [M1]   (exhaustive: singles of size <= NC, v of size <= NV, pre of size <= NP;
       with M1 only the statement M1 is tested)"""
import sys, collections
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude/lb')
from terms import *
NC, NV, NP = map(int, sys.argv[1:4])
ONLY_M1 = len(sys.argv) > 4 and sys.argv[4] == 'M1'
terms, allt = gen(max(NC, NV, NP))
def upto(n): return [t for k in range(n + 1) for t in terms[k]]
def summ(t):
    out = []
    while t != Z: out.append((t[0], t[1], Z)); t = t[2]
    return out
singles = [t for t in upto(NC) if single(t)]
vs = upto(NV); pres = upto(NP)
cnt = collections.Counter(); ex = {}
def note(key, ok, info):
    cnt['%s=%s' % (key, ok)] += 1
    if not ok and (key not in ex or sum(map(size, info)) < sum(map(size, ex[key]))): ex[key] = info
def trig(v, pre, c): return lt(pre, c[1]) and lt((v, Z, Z), c)
for v in vs:
    for pre in pres:
        if ONLY_M1: break
        sp = summ(pre)
        good = [c for c in singles if all(le(c, q) for q in sp) and isOT((v, spArg(v, pre, c), Z))]
        vals = {c: spArg(v, pre, c) for c in good}
        for c in good:
            for c2 in good:
                if not lt(c, c2): continue
                tag = '%s%s' % ('T' if trig(v, pre, c) else 'N', 'T' if trig(v, pre, c2) else 'N')
                note('M2 child ' + tag, le(vals[c], vals[c2]), (v, pre, c, c2))
                if c2[1] != Z:
                    note('M2 child, the larger child has a nonzero argument ' + tag, le(vals[c], vals[c2]), (v, pre, c, c2))
                if c[0] == c2[0]:
                    note('M2 child, same subscript ' + tag, le(vals[c], vals[c2]), (v, pre, c, c2))
    for c in singles:
        ok = [p for p in pres if all(le(c, q) for q in summ(p)) and isOT((v, spArg(v, p, c), Z))]
        vals = {p: spArg(v, p, c) for p in ok}
        for p in ok:
            for p2 in ok:
                if not lt(p, p2): continue
                tag = '%s%s' % ('T' if trig(v, p, c) else 'N', 'T' if trig(v, p2, c) else 'N')
                note('M1 state ' + tag, le(vals[p], vals[p2]), (v, p, p2, c))
for k, n in sorted(cnt.items()): print(n, k)
for k, info in sorted(ex.items()): print('EX', k, [tstr(t) for t in info])
