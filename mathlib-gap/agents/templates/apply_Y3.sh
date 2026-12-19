#!/bin/bash
# Checkpoint 3 of batch Y (the most used rows of /tmp/probe/wave1_direct.tsv): apply to a leanify tree that has
# checkpoints 1 and 2 of batch Y already. Steps: generator, backlog, tools, test articles GapDeviceY4 … GapDeviceY10.
#   LEANIFY_ROOT=/path/to/leanify bash apply.sh
set -e
W=${LEANIFY_ROOT:?set LEANIFY_ROOT}; D=$(dirname "$(readlink -f "$0")")
M=$W/Leanify/Library/TypesModel/Base.lean
grep -q 'abbrev YRelIsoSymmOf' $M || { echo 'checkpoint 2 of batch Y is not applied'; exit 1; }
! grep -q 'abbrev YPullbackOf' $M || { echo 'checkpoint 3 of batch Y is applied already'; exit 1; }
cd "$D" && LEANIFY_ROOT=$W python3 gen3.py                     # Types.lean, TypesModel/Base.lean; bY3.json
cd "$W" && patch -p1 < "$D/nonvocab.patch"                     # mathlib-gap/backlog.md (a section after part 2's)
export PATH=/opt/lean/lean-4.34.0-linux/bin:$PATH
flock -w 7200 /tmp/leanify-build.lock lake build leanify glossary
cd "$D" && LEANIFY_ROOT=$W python3 articles3.py                # tests/GapDeviceY4 … (18 claims each), lakefile.toml
for f in "$D"/proofs/*.Proofs.lean; do a=$(basename "$f" .Proofs.lean); cp "$f" "$W/tests/$a/Proofs.lean"; done
cd "$W" && flock -w 7200 /tmp/leanify-build.lock lake build $(cd "$D/proofs" && ls | sed 's/.Proofs.lean//')
