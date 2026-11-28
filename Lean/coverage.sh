#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")"

restore() {
  local status=$?
  lake -R build || status=1
  exit "$status"
}
trap restore EXIT

lake -R -Kcoverage=true build coverage || exit 1
mkdir -p .lake/coverage
capture=.lake/coverage/stderr.txt
binary=.lake/build-coverage/bin/coverage
run_status=0
report_status=0
"$binary" run 2> "$capture" || run_status=$?
"$binary" report "$capture" || report_status=$?
if [ "$run_status" -ne 0 ] || [ "$report_status" -ne 0 ]; then
  exit 1
fi
