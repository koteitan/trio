#!/bin/bash
# The read fields on a random sample of each set above 100 MB, one set at a time under the shared lock.
cd /home/koteitan/proofs/trio/agents/std-has-inv/frame-holds
for f in $(cat sets_big.txt); do
  while [ "$(free -g | awk '/^Mem:/{print $7}')" -lt 8 ]; do sleep 20; done
  LIVEONLY=1 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 probe_fields.py big_cap100000_live.json 100000 1 $f
done
