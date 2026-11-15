#!/bin/bash
# all 86 sets with qn6.py (the residuals in their Lean forms), then the untriggered form on capped samples (qn7.py).
# the sets of 100 MB or more run one at a time under the shared lock.
cd "$(dirname "$0")"
nice -n 15 python3 qn6.py > qn6_small_sets.log 2>&1
for s in expPt2 std_b ext2 ext2n2 t2ext graftA3 graftQ3; do
  flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 qn6.py $s > qn6_$s.log 2>&1
done
CAP=4000 nice -n 15 python3 qn7.py > qn7_small_sets_cap4000.log 2>&1
echo chain finished > chain_done.txt
