#!/bin/sh
set -eu

cd "$(dirname "$0")"
mkdir -p logs

echo "Running Program 1 (literal CRT bitset scan + controls)..."
python3 -I -B verify_constructions_crt.py > logs/verify_constructions_crt.log
cat logs/verify_constructions_crt.log

echo ""
echo "Running Program 2 (independent collision graph + exact minimizer + rational lemma audits)..."
python3 -I -B verify_independent_graph_and_lemmas.py > logs/verify_independent_graph_and_lemmas.log
cat logs/verify_independent_graph_and_lemmas.log

echo ""
echo "ALL CHECKS COMPLETED SUCCESSFULLY."
