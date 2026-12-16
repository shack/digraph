#!/bin/sh
# Build and run the BFS/DFS benchmark: Lean (`lake exe bench`) vs. plain C (bench/bench.c).
# Usage: [CFLAGS=...] bench/run.sh [nodes] [children per node] [roots]
# CFLAGS: extra flags for the C version, e.g. -DRTDIV -DGROW (see bench/bench.c)
set -e
cd "$(dirname "$0")/.."
lake build bench >/dev/null
mkdir -p .lake/build/bin
cc -O3 -Wall $CFLAGS -o .lake/build/bin/bench-c bench/bench.c
.lake/build/bin/bench "$@"
.lake/build/bin/bench-c "$@"
