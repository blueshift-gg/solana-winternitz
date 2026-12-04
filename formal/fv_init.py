#!/usr/bin/env python3
"""Scaffold and sync a crypto-fv Lean project under <repo>/formal/.

    python3 fv_init.py <repo> [--aeneas REV] [crate ...]   scaffold, add crates, sync
    python3 fv_init.py <repo> --check                       fail if sync would change anything

`--aeneas REV` (native repos) requires Aeneas's Lean library at REV, which brings Mathlib,
and takes the Lean toolchain Aeneas pins at REV. Without it: Mathlib on TOOLCHAIN.

Creates what is missing, never overwrites hand-written files. Regenerates on every run:
the root modules Spec.lean, Claims.lean, Proofs.lean (imports of every module under each
directory), comparator.json's theorem_names (every theorem declared under Claims/), and the
repo copies of fv_witness.lean and this script. For every claim without a proof, writes a
stub Proofs/<Crate>/<claim>.lean restating it with `sorry`, one file per claim (with its
.witness), so provers work on disjoint files.
"""
import json
import re
import sys
import urllib.request
from pathlib import Path

SKILL = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.36.0\n"
STANDARD_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]

MATHLIB = """[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"
"""

AENEAS = """# Aeneas's Lean library at the extractor's commit; it brings Mathlib.
[[require]]
name = "aeneas"
git = "https://github.com/AeneasVerif/aeneas.git"
rev = "{rev}"
subDir = "backends/lean"
"""

LAKEFILE = """name = "formal"
defaultTargets = ["Spec", "Proofs"]

{require}
[[lean_lib]]
name = "Spec"

[[lean_lib]]
name = "Claims"

[[lean_lib]]
name = "Proofs"
"""

CLAIM_MD = """# Formal verification claims

Status: **draft, not approved.** Grade: **none**.

<!-- One section per crate: claims, out of scope, trusted base (with line counts),
artifact class, current grade with failing items, What the claims do not say. -->
"""

WORKFLOW = """name: fv
on:
  pull_request:
  schedule:
    - cron: "0 3 * * *"
jobs:
  fv:
    runs-on: ubuntu-24.04
    timeout-minutes: 30
    defaults:
      run:
        working-directory: formal
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
          submodules: recursive
      - name: Sandbox for lake comparator and lake check
        run: |
          sudo apt-get install -y bubblewrap
          sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
      - name: Lean
        run: |
          curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - uses: actions/cache@v4
        with:
          path: formal/.lake
          key: lake-${{ hashFiles('formal/lean-toolchain', 'formal/lake-manifest.json') }}
      - run: python3 fv_init.py .. --check
      - run: lake exe cache get && lake build
      - run: lake comparator
        if: github.event_name != 'schedule'
      - run: lake comparator --paranoid
        if: github.event_name == 'schedule'
      - run: lake build Claims && lake env lean --run fv_witness.lean
      - run: lake check
      # Generated Spec/Extracted/*/{Funs,Types}.lean are exempt only while the extract job
      # regenerates and diffs them (native repos get both together); without that job an
      # edited extraction would change the proven object unreviewed.
      - name: Trusted-side guard
        if: github.event_name == 'pull_request'
        env:
          GH_TOKEN: ${{ github.token }}
        run: |
          if git diff --name-only "origin/${{ github.base_ref }}...HEAD" -- \\
               Spec Spec.lean Claims Claims.lean comparator.json Cost.lean \\
             | grep -q . ; then
            gh pr view ${{ github.event.number }} --json labels -q '.labels[].name' | grep -qx claims-approved \\
              || { echo "trusted side changed without the claims-approved label"; exit 1; }
          fi
"""

# Native repos (--aeneas): regenerate the extraction with formal/extract.sh (hand-written,
# per repo; link.md) and fail on any diff. With this job present, the guard exempts the
# generated files: a PR that edits them without the matching Rust fails here instead.
EXTRACT_JOB = """  extract:
    runs-on: ubuntu-24.04
    timeout-minutes: 90
    steps:
      - uses: actions/checkout@v4
        with:
          submodules: recursive
      - uses: actions/cache@v4
        with:
          path: |
            ~/aeneas
            ~/.opam
          key: aeneas-@REV@
      - run: bash formal/install-aeneas.sh @REV@ ~/aeneas
      - run: AENEAS=~/aeneas formal/extract.sh
      - run: git diff --exit-code -- formal/Spec/Extracted
"""
GUARD_PATHS = "               Spec Spec.lean Claims Claims.lean comparator.json Cost.lean \\\n"
GUARD_EXEMPT = ("               ':(exclude,glob)Spec/Extracted/*/Funs.lean' "
                "':(exclude,glob)Spec/Extracted/*/Types.lean' \\\n")


# Aeneas's library carries a native bv_decide axiom, so `lake check` (which replays the
# dependencies too) fails in every Aeneas repo; fv_axioms runs the same axiom gate over the
# project's own modules. `lake comparator` still covers everything a claim reaches.
LAKE_CHECK = "      - run: lake check\n"
FV_AXIOMS = "      - run: lake env lean --run fv_axioms.lean\n"


def workflow(aeneas: str | None) -> str:
    if not aeneas:
        return WORKFLOW
    return (WORKFLOW.replace(GUARD_PATHS, GUARD_PATHS + GUARD_EXEMPT)
            .replace(LAKE_CHECK, FV_AXIOMS)
            + EXTRACT_JOB.replace("@REV@", aeneas))


def module_name(crate: str) -> str:
    """`solana-rfc6979` -> `SolanaRfc6979`."""
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[-_]", crate) if p)


def modules_under(formal: Path, root: str) -> list[str]:
    base = formal / root
    if not base.is_dir():
        return []
    return sorted(
        ".".join(p.relative_to(formal).with_suffix("").parts) for p in base.rglob("*.lean")
    )


def root_module(formal: Path, root: str) -> str:
    imports = "".join(f"import {m}\n" for m in modules_under(formal, root))
    return f"-- Generated by fv_init.py: imports every module under {root}/.\n{imports}"


def claims_in(path: Path) -> list[tuple[str, str, list[str]]]:
    """(full name, statement text, header lines) of each theorem in a Claims file. The
    header is the imports, then the `open`s, so a stub elaborates like its claim."""
    lines = path.read_text().splitlines()
    imports = [l for l in lines if l.startswith("import ")]
    imports += [l.strip() for l in lines if l.strip().startswith("open ")]
    stack: list[str | None] = []  # namespace components, None for sections
    out = []
    i = 0
    while i < len(lines):
        l = lines[i].strip()
        if m := re.match(r"namespace\s+(\S+)", l):
            stack.append(m.group(1))
        elif re.match(r"section\b", l):
            stack.append(None)
        elif re.match(r"end\b", l) and stack:
            stack.pop()
        elif m := re.match(r"theorem\s+(\S+)", l):
            start = i
            # `:=` and `sorry` may sit on separate lines; a following theorem must not be
            # swallowed into this one's text.
            while not re.search(r":=\s*sorry\s*$", "\n".join(lines[start : i + 1])):
                i += 1
                if i == len(lines) or re.match(r"\s*theorem\s", lines[i]):
                    sys.exit(f"{path}: theorem {m.group(1)} does not end in ':= sorry'")
            ns = ".".join(s for s in stack if s)
            name = f"{ns}.{m.group(1)}" if ns else m.group(1)
            out.append((name, "\n".join(lines[start : i + 1]), imports))
        i += 1
    return out


def namespaces_of(text_name: str, full: str) -> str:
    return full[: -len(text_name) - 1] if full != text_name else ""


def generated(repo: Path) -> dict[Path, str]:
    """Every file sync owns, with its content."""
    formal = repo / "formal"
    files = {
        formal / "Spec.lean": root_module(formal, "Spec"),
        formal / "Claims.lean": root_module(formal, "Claims"),
        formal / "Proofs.lean": root_module(formal, "Proofs"),
        formal / "fv_witness.lean": (SKILL / "fv_witness.lean").read_text(),
        formal / "fv_init.py": Path(__file__).read_text(),
    }
    lakefile = formal / "lakefile.toml"
    if lakefile.exists() and 'name = "aeneas"' in lakefile.read_text():  # Aeneas repos' CI
        files[formal / "install-aeneas.sh"] = (SKILL / "install-aeneas.sh").read_text()
        files[formal / "fv_axioms.lean"] = (SKILL / "fv_axioms.lean").read_text()
    cfg_path = formal / "comparator.json"
    cfg = json.loads(cfg_path.read_text()) if cfg_path.exists() else {}
    names = [n for p in sorted((formal / "Claims").rglob("*.lean")) for n, _, _ in claims_in(p)]
    cfg = {
        "challenge_module": "Claims",
        "solution_module": "Proofs",
        "theorem_names": names,
        "permitted_axioms": cfg.get("permitted_axioms", STANDARD_AXIOMS),
        "nowitness": cfg.get("nowitness", {}),
    }
    files[cfg_path] = json.dumps(cfg, indent=2) + "\n"
    return files


def stubs(repo: Path) -> dict[Path, str]:
    """A proof stub per claim (grouped with its .witness) not yet in any Proofs file."""
    formal = repo / "formal"
    proofs_text = "\n".join(p.read_text() for p in (formal / "Proofs").rglob("*.lean"))
    out: dict[Path, list[tuple[str, str, list[str]]]] = {}
    for path in sorted((formal / "Claims").rglob("*.lean")):
        crate = path.relative_to(formal / "Claims").with_suffix("")
        for full, text, imports in claims_in(path):
            short = re.match(r"theorem\s+(\S+)", text.strip()).group(1)
            if re.search(rf"theorem\s+{re.escape(short)}\b", proofs_text):
                continue
            base = short.removesuffix(".witness").replace(".", "_")
            out.setdefault(formal / "Proofs" / crate / f"{base}.lean", []).append(
                (namespaces_of(short, full), text, imports))
    files = {}
    for dest, items in out.items():
        if dest.exists():
            continue
        imports = "\n".join(dict.fromkeys(l for _, _, imp in items for l in imp))
        ns = items[0][0]  # one claim and its witness share a namespace
        body = "\n\n".join(text for _, text, _ in items)
        body = f"namespace {ns}\n\n{body}\n\nend {ns}" if ns else body
        files[dest] = f"{imports}\n\n{body}\n"
    return files


def scaffold(repo: Path, crates: list[str], aeneas: str | None) -> dict[Path, str]:
    formal = repo / "formal"
    toolchain, require = TOOLCHAIN, MATHLIB
    if aeneas and not (formal / "lean-toolchain").exists():
        url = f"https://raw.githubusercontent.com/AeneasVerif/aeneas/{aeneas}/backends/lean/lean-toolchain"
        toolchain = urllib.request.urlopen(url).read().decode()
    if aeneas:
        require = AENEAS.format(rev=aeneas)
    files = {
        formal / "lean-toolchain": toolchain,
        formal / "lakefile.toml": LAKEFILE.format(require=require),
        formal / "CLAIM.md": CLAIM_MD,
        repo / ".github" / "workflows" / "fv.yml": workflow(aeneas),
    }
    for crate in crates:  # specs are per primitive (Spec/Sha256.lean), shared across crates
        m = module_name(crate)
        files[formal / "Claims" / f"{m}.lean"] = (
            f"/-! Claims for `{crate}`. Trusted: every theorem ends in `:= sorry`. Import the "
            f"Spec modules they state over. -/\n\nnamespace {m}\n\nend {m}\n")
    return {p: c for p, c in files.items() if not p.exists()}


def main() -> None:
    args = sys.argv[1:]
    if not args:
        sys.exit(__doc__)
    aeneas = None
    if "--aeneas" in args:
        i = args.index("--aeneas")
        aeneas = args[i + 1]
        del args[i : i + 2]
    repo = Path(args[0]).resolve()
    if "--check" in args:
        stale = [p for p, c in generated(repo).items() if not p.exists() or p.read_text() != c]
        if stale:
            sys.exit("out of sync (run fv_init.py):\n" + "\n".join(map(str, stale)))
        print("fv_init: in sync")
        return
    created = scaffold(repo, args[1:], aeneas)
    for p, c in created.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(c)
    (repo / "formal" / "Proofs").mkdir(exist_ok=True)
    stubbed = stubs(repo)
    for p, c in stubbed.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(c)
    for p, c in generated(repo).items():  # after stubs, so Proofs.lean imports them
        p.write_text(c)
    for p in [*created, *stubbed]:
        print(f"created {p.relative_to(repo)}")
    print("synced roots, comparator.json, fv_witness.lean, fv_init.py")


if __name__ == "__main__":
    main()
