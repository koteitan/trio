#!/bin/bash
# wait for a running big-set measurement of this directory, then continue with the remaining sets
cd /home/koteitan/proofs/trio/agents/std-has-inv/frame-holds
while ps -u "$USER" -o cmd --no-headers | grep -q "[p]robe_fields.py big_cap100000_live.json"; do sleep 5; done
./run_big.sh >> big_cap100000_live.log 2>&1
