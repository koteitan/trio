#!/bin/bash
# the rest of run_all.sh: the remaining sets of 100 MB or more with qn6.py (one at a time under the shared lock), then
# the untriggered forms on capped samples of the sets below 100 MB (qn7.py).
cd "$(dirname "$0")"
CAP=4000 nice -n 15 python3 qn7.py > qn7_small_sets_cap4000.log 2>&1
for s in ext2n2 t2ext graftA3 graftQ3; do
  flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 qn6.py $s > qn6_$s.log 2>&1
done
echo chain finished > chain_done.txt
