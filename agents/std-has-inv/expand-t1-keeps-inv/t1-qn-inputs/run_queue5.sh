#!/bin/sh
# the frame statement KeepUpg on the whole small sets; then, under the shared lock, the frame statement and QnUpgR on
# the big sets (capped)
cd /home/koteitan/proofs/trio/agents/std-has-inv/expand-t1-keeps-inv/t1-qn-inputs
CAP=0 NP=2 nice -n 15 python3 probe_fcu.py > probe_fcu_small_full.log 2>&1
SETS=BIG CAP=20000 NP=2 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 probe_fcu.py > probe_fcu_big_cap20000.log 2>&1
SETS=BIG CAP=20000 NP=2 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 probe_upgr.py > probe_upgr_big_cap20000.log 2>&1
