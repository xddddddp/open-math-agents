#!/usr/bin/env bash
# Usage: bash check.sh /path/to/TauCeti
# Place OrdinaryHom.lean beside this script and install elan, Git and Python 3.
set -euo pipefail
proof_dir=$(cd -- "$(dirname -- "$0")" && pwd)
cd -- "${1:?supply the TauCeti checkout directory}"
revision=79495949403d3364e5683261eab326029b24eeea
if [[ $(git rev-parse HEAD) != "$revision" ]]; then
  echo "Expected TauCeti commit $revision" >&2
  exit 1
fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cp "$proof_dir/OrdinaryHom.lean" "$scratch/OrdinaryHom.lean"

# Walk local TauCeti imports to find the external Mathlib cache roots.
# Missing a root here can only cause a source rebuild. Lake resolves the actual build.
python3 - "$scratch" <<'PY'
import re
import sys
from pathlib import Path

work = Path(sys.argv[1])
pattern = re.compile(r"(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)")
def imports(path):
    result = set()
    depth = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        visible = []
        for token in re.split(r"(/-|-\/|--)", line):
            if token == "/-":
                depth += 1
            elif token == "-/" and depth:
                depth -= 1
            elif depth == 0:
                if token == "--":
                    break
                visible.append(token)
        line = "".join(visible).strip()
        if not line or line in ("module", "prelude"):
            continue
        match = pattern.fullmatch(line)
        if not match:
            break
        result.add(match.group(1))
    return result

roots = imports(work / "OrdinaryHom.lean")
if not any(name.startswith("TauCeti.") for name in roots):
    raise SystemExit("Expected a direct TauCeti module import")
pending = list(roots)
seen = set()
mathlib = set()
while pending:
    name = pending.pop()
    if name in seen:
        continue
    seen.add(name)
    if name == "Mathlib" or name.startswith("Mathlib."):
        mathlib.add(name)
        continue
    path = Path(*name.split(".")).with_suffix(".lean")
    if path.is_file():
        pending.extend(imports(path) - seen)
if not mathlib:
    raise SystemExit("No Mathlib cache roots found")
(work / "mathlib").write_text("\n".join(sorted(mathlib)) + "\n")
(work / "modules").write_text("\n".join("+" + name for name in sorted(roots)
    if name == "Mathlib" or name.startswith(("Mathlib.", "TauCeti."))) + "\n")
PY
mapfile -t mathlib < "$scratch/mathlib"
mapfile -t modules < "$scratch/modules"
# Fetch once. CI can discard the compressed download after extraction while
# retaining the unpacked .olean files used for the remainder of the check.
export MATHLIB_NO_CACHE_ON_UPDATE=1
if [[ ${GITHUB_ACTIONS:-} == true ]]; then
  export MATHLIB_CACHE_DIR="$scratch/mathlib-downloads"
fi
lake exe cache get "${mathlib[@]}"
if [[ ${GITHUB_ACTIONS:-} == true ]]; then
  rm -rf -- "$scratch/mathlib-downloads"
fi

export LAKE_CONFIG="$scratch/lake-cache.toml"
export LAKE_ARTIFACT_CACHE=true
export LAKE_RESTORE_ARTIFACTS=true
cat > "$LAKE_CONFIG" <<'TOML'
cache.defaultService = "tauceti-public"
[[cache.service]]
name = "tauceti-public"
kind = "s3"
artifactEndpoint = "https://cache.taucetiproject.org/artifacts"
revisionEndpoint = "https://cache.taucetiproject.org/revisions"
TOML
lake cache get --service tauceti-public --repo TauCetiProject/TauCeti \
  --rev="$revision" --mappings-only
lake build "${modules[@]}"

# Audit the compiled file in a separate process. The allowlist is applied to the
# transitive dependency set computed by Lean, including dependencies from imports.
cat > "$scratch/Audit.lean" <<'LEAN'
import OrdinaryHom
import Lean

#print axioms OMA.S_mo_236540.main

open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``OMA.S_mo_236540.main
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in axioms do
    unless allowed.contains ax do
      throwError "Unapproved axiom in OMA.S_mo_236540.main: {ax}"
LEAN
lean_bin="$(lake env lean --print-prefix)/bin/lean"
lake env bash -eu -c '
  cd -- "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  "$2" -o OrdinaryHom.olean OrdinaryHom.lean
  "$2" Audit.lean
' _ "$scratch" "$lean_bin"
