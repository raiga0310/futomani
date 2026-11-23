#!/usr/bin/env bash
# contract-lens static harness. Every stage is a gate: the script exits
# non-zero at the first failing stage. See HARNESS.md for what each stage
# covers and, just as important, what it does not.
#
# Optional tools (cargo-audit, cargo-deny, cargo-machete) are skipped with a
# visible note when they are not installed, so a partial local setup still
# runs the compiler-based stages. CI installs all of them.
#
# Set OFFLINE=1 to pass --offline to cargo (useful when dependencies are
# already in the local cargo cache and the sandbox has no network).

set -uo pipefail
cd "$(dirname "$0")/.."

OFFLINE_FLAG=""
if [ "${OFFLINE:-0}" = "1" ]; then
    OFFLINE_FLAG="--offline"
fi

stage() {
    printf '\n=== %s ===\n' "$1"
}

failures=0
run() {
    local name="$1"
    shift
    stage "$name"
    if "$@"; then
        echo "ok: $name"
    else
        echo "FAILED: $name" >&2
        failures=$((failures + 1))
    fi
}

run_optional() {
    local name="$1" binary="$2"
    shift 2
    if command -v "$binary" >/dev/null 2>&1; then
        run "$name" "$@"
    else
        stage "$name"
        echo "skipped: $binary is not installed"
    fi
}

run "format (rustfmt)" cargo fmt --check
run "clippy (adopted lints, -D warnings)" cargo clippy $OFFLINE_FLAG --all-targets --all-features -- -D warnings
run "tests" cargo test $OFFLINE_FLAG --all-features
run "rustdoc (broken links are errors)" env RUSTDOCFLAGS="-D warnings" cargo doc $OFFLINE_FLAG --no-deps --all-features
# cargo-audit does not take cargo's --offline flag; it uses its own advisory
# database cache, so OFFLINE_FLAG is deliberately not passed here.
run_optional "dependency audit (cargo-audit)" cargo-audit cargo audit
run_optional "dependency policy (cargo-deny)" cargo-deny cargo deny check
run_optional "unused dependencies (cargo-machete)" cargo-machete cargo machete
# Public-API breaking changes vs a git baseline (default HEAD, i.e. the
# working tree is checked against the last commit). CI passes the PR base
# as SEMVER_BASELINE. Skipped when the tool or a git history is absent.
if command -v cargo-semver-checks >/dev/null 2>&1 && git rev-parse HEAD >/dev/null 2>&1; then
    run "public API semver (cargo-semver-checks)" cargo semver-checks check-release --baseline-rev "${SEMVER_BASELINE:-HEAD}"
else
    stage "public API semver (cargo-semver-checks)"
    echo "skipped: cargo-semver-checks not installed or no git HEAD"
fi

if [ "$failures" -gt 0 ]; then
    printf '\nharness: %d stage(s) failed\n' "$failures" >&2
    exit 1
fi
printf '\nharness: all stages passed\n'
