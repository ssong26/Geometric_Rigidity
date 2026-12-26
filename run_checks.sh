#!/bin/sh
# Runs the numerical checks and writes the results to outputs/. About one minute.
set -e
cd "$(dirname "$0")"; mkdir -p outputs
PY=${PYTHON:-python3}; export PYTHONDONTWRITEBYTECODE=1
$PY checks/check_theorems_1_2.py > outputs/check_theorems_1_2.txt
$PY checks/check_incompressible.py > outputs/check_incompressible.txt
$PY checks/nodet_verify.py > outputs/nodet_verify.txt
cat outputs/*.txt
