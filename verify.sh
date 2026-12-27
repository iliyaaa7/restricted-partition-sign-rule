#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for name in MO486510 TotalVariation ChainMatching OrderedCoupling; do
  echo "Checking $name.lean"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$name.olean" "$name.lean"
done
