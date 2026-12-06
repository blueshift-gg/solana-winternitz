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
# Left out of `generic`: `VerifyingKey`'s derived impls, which need `PhantomData` and
# formatter models Aeneas's library lacks.
(cd "$root" && "$AENEAS/charon/bin/charon" cargo --preset=aeneas \
  --opaque 'solana_winternitz::hash' --opaque 'solana_winternitz::syscalls' \
  --exclude 'solana_winternitz::generic::{impl core::clone::Clone for _}' \
  --exclude 'solana_winternitz::generic::{impl core::marker::Copy for _}' \
  --exclude 'solana_winternitz::generic::{impl core::marker::StructuralPartialEq for _}' \
  --exclude 'solana_winternitz::generic::{impl core::cmp::PartialEq<_> for _}' \
  --exclude 'solana_winternitz::generic::{impl core::cmp::Eq for _}' \
  --exclude 'solana_winternitz::generic::{impl core::fmt::Debug for _}' \
  --exclude 'solana_winternitz::generic::{impl core::hash::Hash for _}' \
  --dest-file "$tmp/solana_winternitz.llbc" >/dev/null)
"$AENEAS/bin/aeneas" -backend lean -split-files -use-lean-modules false -all-computable \
  -dest "$dest" -subdir Spec/Extracted/SolanaWinternitz "$tmp/solana_winternitz.llbc" >/dev/null
rm -f "$dest"/Spec/Extracted/SolanaWinternitz/*_Template.lean
# The crate's vectors as Lean data, so the Lean checks run on what the Rust tests run on.
python3 "$root/formal/vectors.py" "$root/tests/vectors.json" "$dest/Spec/Vectors.lean"
