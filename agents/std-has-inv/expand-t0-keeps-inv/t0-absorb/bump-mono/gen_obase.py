#!/usr/bin/env python3
"""Generate draft_V3AT0OBase.lean: the base of the monotone engine (o_T(g) <= o_N(g) when r is a counted child of g).

The middle part (the counted children of g in M and in N = M[n], their values, the decrease in N) is copied
from Ytosk/lean/Ytosk/V3AT0S1.lean lines 132-224 (the proof of t0_S1AW_node2) with the valuation of M.take x
renamed and the bound `o_T(r) <= omid` taken from a hypothesis.

usage: python3 gen_obase.py > draft_V3AT0OBase.lean
"""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, '../../../../..'))
src = open(os.path.join(root, 'Ytosk/lean/Ytosk/V3AT0S1.lean'), encoding='utf-8').read().split('\n')
mid = src[131:224]          # lines 132..224
assert mid[0].strip().startswith('-- the counted children in `M`'), mid[0]
assert mid[-1].strip().startswith('rw [hclN]; simp only'), mid[-1]
out = []
skip = 0
for ln in mid:
    if skip:
        skip -= 1
        continue
    if ln.strip().startswith("have hlo : ρ'.o r ≤ omid M r L ρ := by"):
        out.append("    have hlo : τ.o r ≤ omid M r L ρ := hle")
        skip = 2
        continue
    out.append(ln.replace("ρ'", "τ").replace('apply hσG d hdr', 'apply (hoffD d hdr).1'))
mid = '\n'.join(out)

head = open(os.path.join(here, 'obase_head.lean.in'), encoding='utf-8').read()
tail = open(os.path.join(here, 'obase_tail.lean.in'), encoding='utf-8').read()
sys.stdout.write(head + mid + '\n' + tail)
