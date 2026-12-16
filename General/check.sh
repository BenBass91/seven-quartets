#!/bin/sh
# Run from the directory containing Quartets.lean.
set -eu
lean --version
lake --version
lake --no-cache build Quartets
lake env lean -t 0 -DwarningAsError=true Inspect.lean
lake env lean --run Replay.lean .lake/build/lib/lean/Quartets.olean
