#!/bin/sh
# The final forms of the residuals on the five big sets, one process at a time under the shared lock.
D=/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-copy-frames
cd $D/kag-prefix/root-edge && CAP=20000 NPROC=1 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 measure_edge_w.py std_b expPt2 ext2n2 ext2 t2ext > measure_edge_w_big.log 2>&1
cd $D/v-dom && CAP=20000 NPROC=1 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 measure_r3.py std_b expPt2 ext2n2 ext2 t2ext > measure_r3_big.log 2>&1
