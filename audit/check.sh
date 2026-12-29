#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean audit/Statements.lean > /dev/null
lake env lean --run audit/ProofAudit.lean
lake env lean --run audit/Replay.lean
