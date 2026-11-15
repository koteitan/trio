#!/bin/bash
# The leaf pairs (TP1LeafG, shape form) on every matrix of the 79 small sets, then on samples of the big sets.
cd /home/koteitan/proofs/trio/agents/std-has-inv/frame-holds
LEAFFAST=1 LIVEONLY=1 nice -n 15 python3 probe_fields.py leaf_full_small.json 0 1 $(cat sets_small.txt) > leaf_full_small.log 2>&1
for f in $(cat sets_big.txt); do
  while [ "$(free -g | awk '/^Mem:/{print $7}')" -lt 8 ]; do sleep 20; done
  LEAFFAST=1 LIVEONLY=1 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 probe_fields.py leaf_big_cap300000.json 300000 1 $f >> leaf_big.log 2>&1
done
