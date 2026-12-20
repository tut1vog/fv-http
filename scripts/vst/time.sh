#!/bin/sh
# TIMECMD for Rocq makefiles (and implementations/curl/Makefile): runs the
# command and appends "<last argument>\t<seconds>\t<exit status>" to
# $FV_TIMING_LOG, so CI can report how long each .v file took.
s=$(date +%s.%N)
"$@"
rc=$?
e=$(date +%s.%N)
for a; do last=$a; done
[ -n "${FV_TIMING_LOG:-}" ] && printf '%s\t%s\t%s\n' "$last" "$(awk -v s="$s" -v e="$e" 'BEGIN { printf "%.1f", e - s }')" "$rc" >> "$FV_TIMING_LOG"
exit $rc
