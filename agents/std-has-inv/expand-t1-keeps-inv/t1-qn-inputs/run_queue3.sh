#!/bin/sh
# the structural patterns on the whole small sets, then QnUpgR on the big sets (capped) under the shared lock
cd /home/koteitan/proofs/trio/agents/std-has-inv/expand-t1-keeps-inv/t1-qn-inputs
CAP=0 NP=2 nice -n 15 python3 probe_flat2.py > probe_flat2_small_full.log 2>&1
SETS=BIG CAP=20000 NP=2 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 probe_upgr.py > probe_upgr_big_cap20000.log 2>&1
