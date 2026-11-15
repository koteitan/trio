#!/bin/sh
# waits for the running probe_wit (graftQ1, graftQ2), then runs the W-candidate probe and seven whole sets of the QR probe
while [ -n "$(pgrep -x -f 'python3 probe_wit.py')" ]; do sleep 5; done
cd /home/koteitan/proofs/trio/agents/std-has-inv/expand-t1-keeps-inv/t1-qn-inputs
CAP=6000 NP=2 nice -n 15 python3 probe_wcand.py > probe_wcand_cap6000.log 2>&1
cd ../t1-qr-inputs
SETS=d3s.pkl,deep2.pkl,deep3.pkl,graftE.pkl,graftD.pkl,graftF.pkl,graftG.pkl CAP=0 NP=2 nice -n 15 python3 probe_qr.py > probe_qr_7sets_full.log 2>&1
