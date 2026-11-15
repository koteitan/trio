"""Graft test of the absorption residual (2026-11-16, agent T0): T0AbsWeakRes4 on the matrices built from the
bases where HUAC-type statements or the absorption fail (the 28-column Bad2 matrix of WfB2SFalse.lean, the
32-column counterexample to HUAC, the 39-column matrix where AbsWN fails, the 44-column matrix of graftU with the
upgrade shape).  For every prefix K (length >= 3) of a base and every a from 1 to (last row-0 entry + 1): the
matrix K ++ [(a,0,0)]; also K ++ [c, (a,0,0)] for one extra column c = (e0+1, b, d), b in 0..(e1+1), d in 0..1.
Only standard matrices below SRO.  The measurement is weak_dep.measure (the failing columns of the drop side,
BadShape1, AbsAt, the shapes, T0AbsWeakRes4).
usage: nice -n 15 python3 graft_abs.py > graft_abs.log"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds')
from common import *
sys.path.insert(0, here)
import importlib.util
spec = importlib.util.spec_from_file_location('weak_dep_local', os.path.join(here, 'weak_dep.py'))
wd = importlib.util.module_from_spec(spec); spec.loader.exec_module(wd)
import re
def parse(s): return [tuple(map(int, t.split(','))) for t in re.findall(r'\(([^)]*)\)', s)]
BASES = {
 'B2S28': parse("(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,2,0)(3,2,0)(4,3,1)(5,3,1)(6,3,0)(4,3,1)(5,3,1)(6,2,0)(5,3,1)(5,3,0)(6,4,1)(7,4,1)(8,3,0)(8,2,0)"),
 'HUAC32': parse("(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,0)(5,3,1)(6,3,1)(7,2,0)(6,3,0)(7,4,1)(8,4,1)(9,2,0)(8,4,0)(9,5,1)(10,5,1)(7,4,1)(8,4,1)(8,4,0)(9,5,1)(10,5,1)(11,2,0)(10,5,0)(11,6,1)"),
 'Abs39': parse("(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,1,0)(12,1,0)(12,0,0)(13,1,1)(14,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,1,0)(15,0,0)"),
 'Upg44': parse("(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,2,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,2,0)(13,1,0)(14,2,1)(13,0,0)(12,3,0)(11,3,1)(12,3,1)(13,1,0)(14,2,0)(15,0,0)"),
}
cnt = collections.Counter(); exs = {}; seen = set(); nstd = 0
def test(M):
    global nstd
    key = tuple(M)
    if key in seen: return
    seen.add(key)
    if not (M < SRO) or not std(M): cnt['not standard'] += 1; return
    nstd += 1
    try: wd.measure(M, cnt, exs)
    except Exception as e: cnt['error'] += 1
for name, M0 in BASES.items():
    for k in range(3, len(M0) + 1):
        K = M0[:k]; e0, e1, e2 = K[-1]
        for a in range(1, e0 + 2): test(K + [(a, 0, 0)])
        for b in range(0, e1 + 2):
            for d in (0, 1):
                c = (e0 + 1, b, d)
                for a in range(1, e0 + 3): test(K + [c, (a, 0, 0)])
print('standard matrices', nstd)
for k_, v in sorted(cnt.items()): print(' ', k_, v)
for k_, v in sorted(exs.items()): print('example [%s]: %s  %s' % (k_, v[1], v[2]))
