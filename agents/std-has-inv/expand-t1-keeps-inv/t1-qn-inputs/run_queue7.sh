#!/bin/sh
# waits for run_queue6.sh, then: KeepUpg / EqUpg on the first 300,000 matrices of each big set, under the shared lock
while [ -n "$(pgrep -f 'run_queue6.sh')" ]; do sleep 5; done
cd /home/koteitan/proofs/trio/agents/std-has-inv/expand-t1-keeps-inv/t1-qn-inputs
SETS=BIG CAP=300000 NP=2 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 probe_fcu.py > probe_fcu_big_cap300000.log 2>&1
