#!/bin/bash
# start run_leaf.sh once the current big-set measurement of this directory has finished
cd /home/koteitan/proofs/trio/agents/std-has-inv/frame-holds
while ps -u "$USER" -o cmd --no-headers | grep -q "[p]robe_fields.py big_cap100000_live.json"; do sleep 5; done
./run_leaf.sh
