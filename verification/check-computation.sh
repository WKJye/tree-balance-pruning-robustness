#!/bin/sh
set -eu
cd "$(dirname "$0")/../computation"
for test in E07/verify_fixed_sensitivity.py E07/verify_pruning.py E07/verify_sampling.py E07/verify_measurement.py E07-1/verify.py E07-2/verify_balance.py E07-2/verify_patterns.py E07-2/verify_single_clone_model.py E07-2/verify_single_clone_examples.py E07-2/verify_shared_mass_threshold.py E07-2/verify_multiclone_witness.py E07-2/verify_multiclone_stars.py E07-2/compare_retained_rankings.py E07-2/compare_topology_rankings.py E07-2/multiclone_outer.py
do
  echo "$test"
  python3 -B "$test"
done
echo 'E07-2/compare_topology_rankings.py --common-cap'
python3 -B E07-2/compare_topology_rankings.py --common-cap
echo 'Checking the regenerated ranking table'
ranking_table=$(mktemp)
trap 'rm -f "$ranking_table"' EXIT
python3 -B ranking_table.py > "$ranking_table"
diff -u ../manuscript/sections/ranking-table.tex "$ranking_table"
