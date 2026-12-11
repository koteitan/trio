#!/bin/bash
# 2026-12-11: beam search below two untopped C2 matrices (21 and 35 columns), FLOOR = the prefix up to c0; OUT is a scratch directory. Run from this directory.
OUT=${OUT:-/tmp}
nice -n 15 python3 ../../../../t2-copy-frames/vra-seed-c/c1-last-dom/c1-lit-untop/gen_beam.py '(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)' 32 3 3000 21 $OUT/c2beam21.pkl '(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(5,2,0)(6,2,0)(6,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)' 2> $OUT/c2beam21.err
nice -n 15 python3 probe_c2jump.py $OUT/c2beam21.pkl 1 > $OUT/c2beam21_jump.log 2>&1
nice -n 15 python3 ../../../../t2-copy-frames/vra-seed-c/c1-last-dom/c1-lit-untop/gen_beam.py '(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)' 40 3 3000 35 $OUT/c2beam35.pkl '(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,0)(5,3,1)(6,3,1)(7,1,0)(6,3,1)(6,3,0)(5,3,1)(6,3,1)(7,1,0)(6,3,1)' 2> $OUT/c2beam35.err
nice -n 15 python3 probe_c2jump.py $OUT/c2beam35.pkl 1 > $OUT/c2beam35_jump.log 2>&1
echo done
