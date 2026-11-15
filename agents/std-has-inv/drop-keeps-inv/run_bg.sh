#!/bin/bash
# usage: run_bg.sh LOG ENV... -- SCRIPT ARGS...   (starts a niced background python job, writes its pid to LOG.pid)
log=$1; shift
envs=()
while [ "$1" != "--" ]; do envs+=("$1"); shift; done
shift
nohup env "${envs[@]}" nice -n 15 python3 "$@" > "$log" 2>&1 &
echo $! > "$log.pid"
