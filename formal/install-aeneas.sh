#!/usr/bin/env bash
# Build Charon and Aeneas at a pinned Aeneas commit. Idempotent: rerun after a failure.
#
#   install-aeneas.sh <aeneas-rev> <dir>
#
# Leaves <dir>/bin/aeneas and <dir>/charon/bin/charon (Charon at Aeneas's charon-pin).
# Needs rustup (Charon builds with its own pinned nightly) and, on macOS, Homebrew.
set -euo pipefail
rev=${1:?aeneas rev}; dir=${2:?install dir}
OCAML=5.3.0

[ -d "$dir/.git" ] || git clone https://github.com/AeneasVerif/aeneas.git "$dir"
cd "$dir" && git fetch -q && git checkout -q "$rev"

if [ "$(uname)" = Darwin ]; then
  command -v opam >/dev/null || brew install opam
  command -v gmake >/dev/null || brew install make   # the system make is too old
  MAKE=gmake
else
  # opam, plus the C toolchain and GMP that Charon's crates and OCaml's zarith link against
  command -v opam >/dev/null && command -v cc >/dev/null && [ -e /usr/include/gmp.h ] || {
    sudo apt-get update -qq
    sudo apt-get install -y -qq opam build-essential pkg-config libgmp-dev; }
  MAKE=make
fi
[ -d "$HOME/.opam" ] || opam init -y --bare --no-setup
opam switch list -s | grep -qx "$OCAML" || opam switch create -y "$OCAML"
eval "$(opam env --switch="$OCAML" --set-switch)"

opam install -y ./src --deps-only --with-test          # a path: `src` alone is a package name
$MAKE setup-charon                                     # Charon at ./charon-pin
opam install -y ./charon/charon.opam ./charon/name_matcher_parser.opam --deps-only
$MAKE

"$dir/bin/aeneas" -help >/dev/null && "$dir/charon/bin/charon" --help >/dev/null
echo "aeneas $(git rev-parse --short HEAD), charon $(tail -1 charon-pin | cut -c1-9): ok"
