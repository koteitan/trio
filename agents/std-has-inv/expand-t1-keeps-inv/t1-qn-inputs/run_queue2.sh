#!/bin/sh
# waits for run_queue.sh, then: the residual QnUpgR on the capped small sets, the flat-step pattern on the whole small sets,
# and QnUpgR on the big sets (capped) under the shared lock
while [ -n "$(pgrep -f 'run_queue.sh')" ]; do sleep 5; done
cd /home/koteitan/proofs/trio/agents/std-has-inv/expand-t1-keeps-inv/t1-qn-inputs
CAP=6000 NP=2 nice -n 15 python3 probe_upgr.py > probe_upgr_cap6000.log 2>&1
CAP=0 NP=2 nice -n 15 python3 probe_flat.py > probe_flat_small_full.log 2>&1
SETS=BIG CAP=20000 NP=2 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 probe_upgr.py > probe_upgr_big_cap20000.log 2>&1
