"""Show S3 configurations with a weak drop at r (2026-11-15, agent T0): the upgrade of r = x - 1, the summands of
V = v(P_1 r) absorbed in v_M(r) = V + W, and whether each absorbed summand q satisfies q <| W.
usage: nice -n 15 python3 show_weak.py SET.pkl [max examples]"""
import sys
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds')
from common import *
from pv2 import load
import ytosk_eval2 as Y2
def last(t):
    while t and t[2]: t = t[2]
    return t if not t else (t[0], t[1], Z)
sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
f = [s for s in sets if s.split('/')[-1] == sys.argv[1]][0]
mx = int(sys.argv[2]) if len(sys.argv) > 2 else 5
found = []; cnt = collections.Counter()
for m in load(f):
    M = list(map(tuple, m)); x = len(M) - 1
    if not M < SRO or x < 2 or M[x][1] != 0 or M[x][2] != 0 or M[x] == (0, 0, 0): continue
    e = Y2.Ev2(M); r = e.par(0, x)
    if r is None: continue
    g = e.par(0, r)
    if g is None: continue
    p = e.par(0, g)
    if p is None or M[p][1] == 0 or M[p][2] == 0 or M[g] != e.bump(p): continue
    C = Ctx(M); T = Ctx(M[:x])
    if not (C.ok and T.ok): continue
    if lhd(T.o(r), C.o(r)): continue
    cnt['S3 weak'] += 1
    k = C.upg(r)
    V = C.vOpt1(r); W = last(C.v(k)) if k is not None else None
    absorbed = [q for q in summ(V) if W is not None and lt(q, W)]
    cnt['upgrade target is g = %s' % (k == g)] += 1
    cnt['number of absorbed summands = %d' % len(absorbed)] += 1
    cnt['some absorbed summand is not <| W = %s' % any(not lhd(q, W) for q in absorbed)] += 1
    found.append((len(M), M, r, g, p, k, V, W, absorbed, C.v(r), T.v(r)))
found.sort(key=lambda t: t[0])
for k_, v in sorted(cnt.items()): print(v, k_)
for (n, M, r, g, p, k, V, W, absorbed, vr, vt) in found[:mx]:
    print('---', n, mstr(M)); print('  r,g,p,upg', r, g, p, k)
    print('  V =', tstr(V)); print('  W =', tstr(W)); print('  v_M(r) =', tstr(vr)); print('  v_T(r) =', tstr(vt))
    for q in absorbed: print('  absorbed', tstr(q), ' q <| W:', lhd(q, W))
