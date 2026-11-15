#!/bin/bash
# after the leaf run on the big sets, measure the read fields on samples of the remaining big sets (1 worker)
cd /home/koteitan/proofs/trio/agents/std-has-inv/frame-holds
while ps -u "$USER" -o cmd --no-headers | grep -q "[r]un_leaf.sh"; do sleep 5; done
./run_big.sh >> big_cap100000_live.log 2>&1
