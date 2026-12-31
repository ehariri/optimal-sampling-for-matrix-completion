#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build
python3 audit/dependencies.py
lake env lean audit/Check.lean
lake env lean audit/Statement.lean
lake env lean --run audit/Replay.lean
