#!/bin/bash
# R8-U5 Step 2: full gated run, in spec order.  Any failure (or missing completion marker) stops the run.
# Needs python3 (stdlib) and gcc; no network.  Usage: BUILD=/some/empty/dir bash run_all.sh   (resumable via $BUILD)
set -euo pipefail; cd "$(dirname "$0")"; : "${BUILD:?set BUILD}"; export R8_BUILD="$BUILD"; mkdir -p data "$BUILD"
need(){ grep -q "$2" "$1" || { echo "MISSING MARKER $2 in $1"; exit 1; }; echo "ok  $1  [$2]"; }
python3 S1_verify_U3_U4.py > S1_verify_U3_U4.out 2>&1;  need S1_verify_U3_U4.out "S1-COMPLETE-MARKER"
python3 P0_calibration.py  > P0_calibration.out  2>&1;  need P0_calibration.out "P0-CALIBRATION-COMPLETE: PASS"   # gate g0
python3 words.py > words.out
python3 run_A.py N "$BUILD/algA_N.txt" >/dev/null; python3 run_A.py F "$BUILD/algA_F.txt" >/dev/null; python3 algB.py "$BUILD/algB.txt" >/dev/null
for f in algA_N algA_F algB; do gzip -9nc "$BUILD/$f.txt" > data/$f.txt.gz; done
python3 P1_crosscheck.py > P1_crosscheck.out 2>&1;      need P1_crosscheck.out "P1-CROSSCHECK-COMPLETE"
python3 rd_run.py "$BUILD/RD_spec.out" 5000000 66,33,33,33,33 0 >/dev/null;       cp "$BUILD/RD_spec.out" .;   need RD_spec.out "RD-COMPLETE"
python3 rd_run.py "$BUILD/RD_biased.out" 5000000 66,33,33,33,33 0.75 >/dev/null;  cp "$BUILD/RD_biased.out" .; need RD_biased.out "RD-COMPLETE"
for t in 1_2 11_20 57_100 577_1000; do python3 P3_gen.py ${t%_*} ${t#*_} 20 20 30 data/P3_$t.json.gz > P3_gen_$t.out 2>&1; need P3_gen_$t.out "undecided=0"; done
python3 P3_check.py data/P3_1_2.json.gz data/P3_11_20.json.gz data/P3_57_100.json.gz data/P3_577_1000.json.gz > P3_check.out 2>&1; need P3_check.out "P3-CHECK-COMPLETE"
python3 P3_control.py > P3_control.out 2>&1;            need P3_control.out "P3-CONTROL-COMPLETE"
sha256sum *.py *.c run_all.sh > SHA256SUMS.txt
echo "RUN-ALL-COMPLETE"
