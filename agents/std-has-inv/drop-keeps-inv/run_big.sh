#!/bin/bash
# usage: run_big.sh LOG ENV... -- SCRIPT ARGS...   (as run_bg.sh, under the shared lock for the set files above 100 MB)
log=$1; shift
envs=()
while [ "$1" != "--" ]; do envs+=("$1"); shift; done
shift
nohup flock /home/koteitan/proofs/trio/tmp/bigset.flock env "${envs[@]}" nice -n 15 python3 "$@" > "$log" 2>&1 &
echo $! > "$log.pid"
