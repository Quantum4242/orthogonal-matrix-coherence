#!/usr/bin/env bash
# Fresh source build; dependencies pinned, no private credentials or project cache.
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
WORK=$(mktemp -d "${TMPDIR:-/tmp}/orthogonal-coherence.XXXXXX")
if ! command -v lean >/dev/null || ! lean --version | grep -q '4.36.0'; then
  [[ $(uname -s) == Linux && $(uname -m) == x86_64 ]]
  curl -fLsS https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst | tar --zstd -xf - -C "$WORK"
  export PATH="$WORK/lean-4.36.0-linux/bin:$PATH"
fi
lean --version
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$WORK/mathlib"
cd "$WORK/mathlib"
[[ $(git rev-parse HEAD) == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
export MATHLIB_CACHE_DIR="$WORK/cache"
mkdir -p "$MATHLIB_CACHE_DIR"
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Basic.Real.Basic Mathlib.Tactic
for name in Coherence Rigidity Conference; do cp "$ROOT/Lean/$name.lean" .; done
if grep -En '\b(sorry|admit|native_decide|axiom)\b' Coherence.lean Rigidity.lean Conference.lean; then echo 'Forbidden declaration or tactic'; exit 1; fi
lake env bash -c 'set -euo pipefail; export LEAN_PATH="$LEAN_PATH:$PWD"; for m in Coherence Rigidity Conference; do lean -o "$m.olean" "$m.lean"; done' | tee "$WORK/compile.log"
! grep -q 'sorryAx' "$WORK/compile.log"
lake env bash -c 'set -euo pipefail; export LEAN_PATH="$LEAN_PATH:$PWD"; for m in Coherence Rigidity Conference; do leanchecker --verbose "$m"; done' | tee "$WORK/replay.log"
echo 'Fresh compilation and official replay completed for all three modules.'
