#!/usr/bin/env bash
# Fast development loop: build with Lean's kernel switched off and let nano-lean
# (https://github.com/sdiehl/nano-lean, a parallel, cached type checker) check the
# result instead. NOT a verification: finish every milestone with ./script/verify.sh.
#
# Usage:
#   ./script/fast.sh <command> [args...]
#
# Commands:
#   setup [--root DIR] Install nano-lean (nl-fast, nl-watch) and olean-export with cargo
#                      (DIR: the cargo install root, binaries in DIR/bin; default ~/.cargo).
#   build [targets]    lake build without the kernel (default: the default targets).
#   lean <file>        Elaborate one file without the kernel; its imports are built first.
#   check [--audit] [modules]
#                      build, then check every declaration of the modules and of everything
#                      they import with nano-lean (default: the default targets). --audit
#                      rechecks the declarations the cache records as accepted as well.
#   watch [modules]    Rebuild and recheck on every save (nl-watch); Ctrl-C to stop.
#   lake <args>...     Run any lake command with the fast configuration.
#   pins               Print the pinned versions as shell assignments (for cluster jobs).
#   clean              Remove the fast build directory, the nano-lean cache and the prelude.
#   -h, --help         Show this help.
#
# Environment:
#   NANO_LEAN_JOBS     Checker threads (default: all cores).
#   NANO_LEAN_REV      nano-lean tag installed by `setup` (default: v0.5.3).
#   OLEAN_EXPORT_REV   olean-export version installed by `setup` (default: 0.10.0, the
#                      version nano-lean v0.5.3 is built against).
#   NANO_LEAN_RUST     Rust toolchain used by `setup` when the default rustc is older
#                      than 1.95 (default: 1.97.1, installed with rustup).
#
# How it works: .lake/lakefile.fast.toml is regenerated from lakefile.toml on every run.
# It is the same package with `debug.skipKernelTC = true` and its own build directory
# .lake/build-fast, so the official build in .lake/build (used by `lake build`, the
# editor, the blueprint and ./script/verify.sh) never contains unchecked declarations.
#
# What nano-lean is asked to do (nano-lean.toml at the repository root, read by nl-fast
# and nl-watch; see docs/TRUST.md of nano-lean):
#   prelude  the primitives that every checker reduces by name (Nat.add, ...) must be those
#            of .lake/nano-lean.prelude.blean, an export of `Init` that `check` makes with
#            olean-export from the toolchain's own .olean files (once per toolchain);
#   axioms   the modules and their imports may declare no axiom other than propext,
#            Classical.choice, Quot.sound and sorryAx (`Init` declares sorryAx, so a `sorry`
#            is NOT rejected here; an `axiom` of the project is);
#   cache    accepted declarations are recorded in .lake/nano-lean.accepted and skipped on
#            the next run. The file is trusted input: nothing but nl-fast may write it.
#            `check --audit` rechecks everything and fails if it records a rejected one.
# The first `check` goes through all of Mathlib (about half a minute, 12 GiB of memory).

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=lib.sh
source "$SCRIPT_DIR/lib.sh"
cd "$ROOT_DIR"

FAST_CONFIG=".lake/lakefile.fast.toml"
FAST_BUILD_DIR=".lake/build-fast"
FAST_BIN=".lake/fast-bin"
NANO_CONFIG="nano-lean.toml"                    # prelude, axioms, cache (tracked)
NANO_CACHE=".lake/nano-lean.accepted"           # the `cache` of $NANO_CONFIG
NANO_PRELUDE=".lake/nano-lean.prelude.blean"    # the `prelude` of $NANO_CONFIG
NANO_LEAN_REPO="https://github.com/sdiehl/nano-lean"
NANO_LEAN_REV="${NANO_LEAN_REV:-v0.5.3}"
OLEAN_EXPORT_REV="${OLEAN_EXPORT_REV:-0.10.0}"
NANO_LEAN_RUST="${NANO_LEAN_RUST:-1.97.1}"
NANO_LEAN_MIN_RUSTC=95   # nano-lean's dependencies need rustc >= 1.95
JOBS="${NANO_LEAN_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}"

# ---------------------------------------------------------------------------
# fast configuration
# ---------------------------------------------------------------------------

# Regenerate $FAST_CONFIG from lakefile.toml: add the build directory to the top-level
# keys (they must precede the first table) and the option to [leanOptions]. Written to a
# file of its own and renamed, so that concurrent runs never read a partial file.
write_fast_config() {
  [ -f lakefile.toml ] || die "lakefile.toml not found (a lakefile.lean is not supported by this script)"
  mkdir -p .lake
  local tmp="$FAST_CONFIG.tmp.$$"
  awk -v dir="$FAST_BUILD_DIR" '
    BEGIN { top = 0; opts = 0 }
    !top && /^buildDir[ \t]*=/ { next }
    !top && /^\[/ { print "buildDir = \"" dir "\""; print ""; top = 1 }
    { print }
    /^\[leanOptions\][ \t]*(#.*)?$/ { print "debug.skipKernelTC = true"; opts = 1 }
    END {
      if (!top) print "buildDir = \"" dir "\""
      if (!opts) { print ""; print "[leanOptions]"; print "debug.skipKernelTC = true" }
    }' lakefile.toml > "$tmp"
  if cmp -s "$tmp" "$FAST_CONFIG" 2>/dev/null; then
    rm -f "$tmp"
  else
    mv -f "$tmp" "$FAST_CONFIG"
  fi
}

fast_lake() { lake -f "$FAST_CONFIG" "$@"; }

need_lake() {
  require_cmd lake "Install elan: https://github.com/leanprover/elan"
  write_fast_config
}

need_nano() {
  require_cmd "$1" "Install nano-lean with: ./script/fast.sh setup"
}

# The modules checked by default: the default targets of lakefile.toml (every library of
# the project), else the first library.
default_modules() {
  local mods
  mods="$(sed -n -E 's/^defaultTargets[[:space:]]*=[[:space:]]*\[(.*)\].*/\1/p' lakefile.toml | head -n 1 | tr -d '" ' | tr ',' ' ')"
  [ -n "${mods// /}" ] || mods="$(project_lib_name)"
  [ -n "${mods// /}" ] || die "could not read the default targets or the library name from lakefile.toml"
  echo "$mods"
}

# The trusted export of `Init` that nano-lean compares the primitives with. It is made
# from the .olean files of the toolchain alone (LEAN_PATH unset), once per toolchain and
# olean-export version.
ensure_prelude() {
  need_nano olean-export
  [ -f "$NANO_CONFIG" ] || die "$NANO_CONFIG not found (it holds the prelude, axiom and cache settings of nano-lean)"
  local prefix stamp
  prefix="$(lean --print-prefix)" || die "cannot find the Lean toolchain (lean --print-prefix)"
  stamp="$(lean --version) / olean-export $OLEAN_EXPORT_REV"
  if [ -s "$NANO_PRELUDE" ] && [ "$(cat "$NANO_PRELUDE.stamp" 2>/dev/null)" = "$stamp" ]; then
    return 0
  fi
  info "Exporting Init of the toolchain as the trusted prelude ($NANO_PRELUDE)"
  mkdir -p .lake
  env -u LEAN_PATH LEAN_SYSROOT="$prefix" olean-export Init -f blean -q -o "$NANO_PRELUDE.tmp.$$" \
    || { rm -f "$NANO_PRELUDE.tmp.$$"; die "olean-export could not export Init from $prefix"; }
  mv -f "$NANO_PRELUDE.tmp.$$" "$NANO_PRELUDE"
  printf '%s\n' "$stamp" > "$NANO_PRELUDE.stamp"
}

# ---------------------------------------------------------------------------
# commands
# ---------------------------------------------------------------------------

cmd_setup() {
  local root_args=() minor cargo_tc=()
  while [ $# -gt 0 ]; do
    case "$1" in
      --root) [ $# -ge 2 ] || die "--root requires a directory"; root_args=(--root "$2"); shift 2 ;;
      *) die "unknown argument for setup: $1" ;;
    esac
  done
  require_cmd cargo "Install Rust with rustup: https://rustup.rs/"
  minor="$(rustc --version 2>/dev/null | sed -E -n 's/^rustc 1\.([0-9]+)\..*/\1/p' || true)"
  if [ -z "$minor" ] || [ "$minor" -lt "$NANO_LEAN_MIN_RUSTC" ]; then
    require_cmd rustup "nano-lean needs rustc >= 1.$NANO_LEAN_MIN_RUSTC; install rustup (https://rustup.rs/) or a newer Rust"
    info "rustc is older than 1.$NANO_LEAN_MIN_RUSTC; installing the Rust toolchain $NANO_LEAN_RUST with rustup"
    rustup toolchain install "$NANO_LEAN_RUST" --profile minimal
    cargo_tc=("+$NANO_LEAN_RUST")
  fi
  info "Installing nano-lean $NANO_LEAN_REV with cargo (a few minutes the first time)"
  # The package is named: the repository also holds a fuzzing crate with binaries.
  cargo ${cargo_tc[@]+"${cargo_tc[@]}"} install --locked ${root_args[@]+"${root_args[@]}"} \
    --git "$NANO_LEAN_REPO" --tag "$NANO_LEAN_REV" nano-lean
  info "Installing olean-export $OLEAN_EXPORT_REV with cargo (it writes the trusted prelude)"
  cargo ${cargo_tc[@]+"${cargo_tc[@]}"} install --locked ${root_args[@]+"${root_args[@]}"} \
    olean-export --version "$OLEAN_EXPORT_REV"
  if [ ${#root_args[@]} -eq 0 ]; then
    command -v nl-fast >/dev/null 2>&1 && command -v olean-export >/dev/null 2>&1 \
      || warn "the binaries are installed but not in PATH; add the cargo bin directory (~/.cargo/bin) to PATH"
  fi
  ok "nano-lean $NANO_LEAN_REV (nl-fast, nl-watch) and olean-export $OLEAN_EXPORT_REV are installed"
}

cmd_build() {
  need_lake
  # shellcheck disable=SC2046
  [ $# -gt 0 ] || set -- $(default_modules)
  info "Building $* without the kernel ($FAST_BUILD_DIR)"
  fast_lake build "$@"
}

cmd_lean() {
  [ $# -ge 1 ] || die "usage: ./script/fast.sh lean <file> [-- <lean args>...]"
  need_lake
  fast_lake lean "$@"
}

cmd_check() {
  local audit=() rc=0
  if [ "${1:-}" = --audit ]; then audit=(--cache-audit); shift; fi
  need_nano nl-fast
  need_nano olean-export
  # shellcheck disable=SC2046
  [ $# -gt 0 ] || set -- $(default_modules)
  cmd_build "$@"
  ensure_prelude
  local roots; roots="$(IFS=,; echo "$*")"
  info "Checking $* and their imports with nano-lean $NANO_LEAN_REV ($JOBS threads${audit[0]+, cache audit})"
  # prelude, axioms and cache come from $NANO_CONFIG in the current directory
  fast_lake env nl-fast --olean "$roots" -j "$JOBS" --quiet ${audit[@]+"${audit[@]}"} || rc=$?
  case "$rc" in
    0) ok "nano-lean accepts $* (not a verification; run ./script/verify.sh at the next milestone)" ;;
    1) die "nano-lean rejected a declaration, an axiom or the prelude (see above)" ;;
    *) die "nano-lean could not settle the check (exit code $rc; see above)" ;;
  esac
}

cmd_watch() {
  need_nano nl-watch
  need_lake
  # shellcheck disable=SC2046
  [ $# -gt 0 ] || set -- $(default_modules)
  ensure_prelude
  # nl-watch calls `lake build` and `lake env` itself; this shim makes those calls use
  # the fast configuration.
  local real_lake; real_lake="$(command -v lake)"
  case "$real_lake" in "$ROOT_DIR/$FAST_BIN"/*) die "PATH already contains $FAST_BIN; start from a clean shell" ;; esac
  mkdir -p "$FAST_BIN"
  printf '#!/bin/sh\nexec "%s" -f "%s" "$@"\n' "$real_lake" "$FAST_CONFIG" > "$FAST_BIN/lake"
  chmod +x "$FAST_BIN/lake"
  info "Watching $* (kernel off, nano-lean with $JOBS threads); Ctrl-C to stop"
  PATH="$ROOT_DIR/$FAST_BIN:$PATH" exec nl-watch "$@" -j "$JOBS"
}

cmd_lake() {
  need_lake
  fast_lake "$@"
}

cmd_pins() {
  printf 'NANO_LEAN_REV=%s\nOLEAN_EXPORT_REV=%s\nNANO_LEAN_RUST=%s\n' \
    "$NANO_LEAN_REV" "$OLEAN_EXPORT_REV" "$NANO_LEAN_RUST"
}

cmd_clean() {
  info "Removing $FAST_BUILD_DIR, $FAST_CONFIG, $FAST_BIN, $NANO_CACHE and $NANO_PRELUDE"
  rm -rf "$FAST_BUILD_DIR" "$FAST_CONFIG" "$FAST_CONFIG".tmp* "$FAST_BIN" "$NANO_CACHE" \
    "$NANO_PRELUDE" "$NANO_PRELUDE".stamp "$NANO_PRELUDE".tmp*
}

[ $# -gt 0 ] || { usage >&2; exit 2; }
cmd="$1"; shift
case "$cmd" in
  setup)     cmd_setup "$@" ;;
  build)     cmd_build "$@" ;;
  lean)      cmd_lean "$@" ;;
  check)     cmd_check "$@" ;;
  watch)     cmd_watch "$@" ;;
  lake)      cmd_lake "$@" ;;
  pins)      cmd_pins ;;
  clean)     cmd_clean "$@" ;;
  -h|--help) usage ;;
  *)         die "unknown command: $cmd (see --help)" ;;
esac
