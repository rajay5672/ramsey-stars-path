#!/bin/sh
# Usage: sh run_logged.sh <logname> <script.py> [args...]
# Runs a verification script from this folder and writes its output, with a header, to <logname>.
PY="${PY:-python}"
log="$1"; shift
{
  echo "command: python -X utf8 $*"
  echo "folder: verification/"
  echo "python: $("$PY" -c 'import sys; print(sys.version.split()[0])')"
  echo "started: $(date -u '+%Y-%m-%d %H:%M:%S UTC')"
  echo "----- output -----"
} > "$log"
start=$(date +%s)
"$PY" -X utf8 "$@" >> "$log" 2>&1
code=$?
end=$(date +%s)
{
  echo "----- end -----"
  echo "exit code: $code"
  echo "wall time: $((end - start)) s"
} >> "$log"
exit $code
