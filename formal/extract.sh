#!/usr/bin/env bash
# Regenerate the Aeneas extraction under Spec/Extracted/ from the Rust, and Spec/Vectors.lean
# from tests/vectors.json. CI runs it and fails on any diff, so the generated files always
# match what they claim to be.
#
#   AENEAS=<aeneas checkout> formal/extract.sh [dest]     (dest defaults to formal/)
set -euo pipefail
: "${AENEAS:?set AENEAS to the Aeneas checkout (README.md pins the commit)}"
root=$(cd "$(dirname "$0")/.." && pwd); dest=${1:-$root/formal}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

# The whole verify-only crate (no `sign` feature). The Keccak wrapper and the syscall
# declaration stay opaque; `ref_from_bytes` is a pointer cast Aeneas does not take.
(cd "$root" && "$AENEAS/charon/bin/charon" cargo --preset=aeneas \
  --opaque 'solana_winternitz::hash' --opaque 'solana_winternitz::syscalls' \
  --exclude 'solana_winternitz::_::ref_from_bytes' \
  --dest-file "$tmp/solana_winternitz.llbc" >/dev/null)
"$AENEAS/bin/aeneas" -backend lean -split-files -use-lean-modules false -all-computable \
  -dest "$dest" -subdir Spec/Extracted/SolanaWinternitz "$tmp/solana_winternitz.llbc" >/dev/null
rm -f "$dest"/Spec/Extracted/SolanaWinternitz/*_Template.lean
# The crate's vectors as Lean data, so the Lean checks run on what the Rust tests run on.
python3 "$root/formal/vectors.py" "$root/tests/vectors.json" "$dest/Spec/Vectors.lean"
