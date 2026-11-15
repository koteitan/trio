#!/bin/bash
# resume the last-column sweep (1 worker) once the capped run cap6000_hole has finished
cd /home/koteitan/proofs/trio/agents/std-has-inv/frame-holds
while ps -u "$USER" -o cmd --no-headers | grep -q "[p]robe_fields.py cap6000_hole.json"; do sleep 5; done
LIVEONLY=1 nice -n 15 python3 probe_lastcol.py lastcol.json 600 45 1 $(cat sets_small.txt) >> lastcol.log 2>&1
