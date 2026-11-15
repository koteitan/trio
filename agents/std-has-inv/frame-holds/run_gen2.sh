#!/bin/bash
# Second generation: mutations of the non-standard matrices that have every carried field (1 worker).
cd /home/koteitan/proofs/trio/agents/std-has-inv/frame-holds
rm -f carryok_gen1.txt.* carryok_gen1.txt
S=/home/koteitan/proofs/trio/tmp
DUMPOK=carryok_gen1.txt LEAFONLY=1 LIVEONLY=1 nice -n 15 python3 probe_nonstd.py gen1_dump.json 50 40 1 $S/ytosk-handoff/sets/cbadext.pkl > gen1_dump.log 2>&1
DUMPOK=carryok_gen1.txt BADONLY=1 LIVEONLY=1 nice -n 15 python3 probe_nonstd.py gen1_dump.json 60 40 1 $S/wf/WfQnE/graftQ1.pkl >> gen1_dump.log 2>&1
DUMPOK=carryok_gen1.txt AUSONLY=1 LIVEONLY=1 nice -n 15 python3 probe_nonstd.py gen1_dump.json 60 45 1 $S/wf/WfExQ/graftU.pkl >> gen1_dump.log 2>&1
cat carryok_gen1.txt.* | sort -u > carryok_gen1.txt
LIVEONLY=1 nice -n 15 python3 probe_nonstd.py gen2.json 200 46 1 carryok_gen1.txt > gen2.log 2>&1
