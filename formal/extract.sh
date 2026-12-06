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

# The whole verify-only crate (no `sign` feature). The hash implementations and the
# syscall declarations stay opaque: the code is generic over `Hash`, and so are the claims.
# Left out of `generic`: `ref_from_bytes`, a pointer cast Aeneas does not take; the
# `Debug` and `Hash` impls, which it cannot translate; and the `From<_> for [u8; N]`
# impls, which it gives one name.
(cd "$root" && "$AENEAS/charon/bin/charon" cargo --preset=aeneas \
  --opaque 'solana_winternitz::hash' --opaque 'solana_winternitz::syscalls' \
  --exclude 'solana_winternitz::generic::_::ref_from_bytes' \
  --exclude 'solana_winternitz::generic::{impl core::fmt::Debug for _}' \
  --exclude 'solana_winternitz::generic::{impl core::hash::Hash for _}' \
  --exclude 'solana_winternitz::generic::{impl core::convert::From<_> for _}' \
  --dest-file "$tmp/solana_winternitz.llbc" >/dev/null)
"$AENEAS/bin/aeneas" -backend lean -split-files -use-lean-modules false -all-computable \
  -dest "$dest" -subdir Spec/Extracted/SolanaWinternitz "$tmp/solana_winternitz.llbc" >/dev/null
rm -f "$dest"/Spec/Extracted/SolanaWinternitz/*_Template.lean
# The crate's vectors as Lean data, so the Lean checks run on what the Rust tests run on.
python3 "$root/formal/vectors.py" "$root/tests/vectors.json" "$dest/Spec/Vectors.lean"
