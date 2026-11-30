#!/bin/sh
# Build every imported module, then run the guarded axiom audit.
set -eu
project_root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$project_root"
./scripts/lake.sh build
./scripts/lake.sh env lean Audit.lean
