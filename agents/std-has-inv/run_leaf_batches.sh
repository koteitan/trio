#!/bin/bash
# The six batches of leaf probes of agents/std-has-inv on one set (2026-12-11), as in the *_std_b.log runs:
#   t2leaves  (t = 2 leaves and top residuals), surj (c1-rules, c2-base), dropleaves (hard-gap, bump-abs, upg-abs, bump-weak-src),
#   t01 (t = 0, 1 leaves: abs-weak, s2/s3 seeds, keep-upg, qn-bad-calls, t1-qr-inputs), copyleaves (root-edge,
#   c1-last-dom, moving-comps, fd-inputs, copy-levels), c2leaves (c2-base, c2-last-frame, vra-seed-c).
# usage: nice -n 15 ./run_leaf_batches.sh SET.pkl STRIDE NPROC OUTDIR
# Each batch writes OUTDIR/<batch>.log (probe_others_graft.py: counters, then EX lines with the smallest example).
# Nonzero failure counters that are expected (forms known to be false or stronger than needed):
#   probe_path "ung fail", "ung bg fail"; measure_edge_m "RootEdgeM: shape FAILS"; p8_rules "RuleC (w = r: False)=True";
#   probe_seedc "B0.fail"; probe_c2lit "W in v_N(c0): False, ..."; probe_bad "cand" (candidates, not bad calls).
# Any other counter with "fail", "False" or "exception" is worth a look.
# Not in these batches: frame-qn and frame-leaf (LIVEONLY=1 python3 frame-holds/probe_fields.py OUT.json 0 NPROC SET.pkl),
# and the probes of c2-chain-path, which need C2 matrices (they are rare outside the C2 sets of that directory).
SET=$1; ST=$2; NP=$3; O=$4
A=/home/koteitan/proofs/trio/agents
T2=$A/std-has-inv/expand-t2-keeps-inv
P=$A/std-has-inv/probe_others_graft.py
mkdir -p "$O"
EXTRA_PATHS=$T2/t2-copy-frames/vra-seed-c/c1-last-dom:$T2/t2-copy-frames/vra-copy-esc/esc-with-vra/copy-levels:$T2/t2-copy-frames/vra-seed-c:$T2/t2-seed-frames/c2-root-frames/c2-q-frame \
  python3 $P "$SET" $ST $NP measure_esc2 measure_hn86 measure_rest86 measure_sibv measure_strict probe_t2vrak probe_abs probe_rel probe_svfs probe_c1 probe_path probe_seedc qcutl_n3 > "$O/t2leaves.log" 2>&1
EXTRA_PATHS=$A/eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c:$A/eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/c1-rules \
  python3 $P "$SET" $ST $NP p5_cbase p8_rules > "$O/surj.log" 2>&1
EXTRA_PATHS=$A/std-has-inv/drop-keeps-inv \
  python3 $P "$SET" $ST $NP probe_ab probe_gap7 probe_ua probe_wcu2 > "$O/dropleaves.log" 2>&1
EXTRA_PATHS=$A/std-has-inv/expand-t0-keeps-inv/t0-absorb:$A/std-has-inv/expand-t1-keeps-inv/t1-qn-inputs:$A/std-has-inv/expand-t1-keeps-inv/t1-qr-inputs:$A/std-has-inv/expand-t0-keeps-inv/t0-seeds \
  python3 $P "$SET" $ST $NP absorb probe_bad probe_fcu2 probe_qr probe_upgr resid > "$O/t01.log" 2>&1
EXTRA_PATHS=$T2/t2-copy-frames/kag-prefix/root-edge:$T2/t2-copy-frames/vra-seed-c/c1-last-dom:$T2/t2-copy-frames/kag-prefix/moving-comps:$T2/t2-copy-frames/fd-shift/fd-inputs:$T2/t2-copy-frames/vra-copy-esc/esc-with-vra/copy-levels \
  python3 $P "$SET" $ST $NP measure_edge_m measure_edge_w probe_c1 probe_kg3 probe_low probe_path > "$O/copyleaves.log" 2>&1
EXTRA_PATHS=$A/eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c:$T2/t2-copy-frames/vra-seed-c/c2-last-frame:$T2/t2-copy-frames/vra-seed-c \
  python3 $P "$SET" $ST $NP p5_cbase probe_c2lit probe_seedc > "$O/c2leaves.log" 2>&1
