#!/usr/bin/env bash
# Run one full mutation-cycle record on top of mutate-and-build.sh: a labeled
# mutate+build, an optional restore-hash verification, and a rebuild of the
# same targets to confirm the restored pass. This is the evidentiary record
# this repo's slice plans require per fixture (baseline pass / exact mutation
# / intended failure / restored pass) as one auditable command instead of an
# ad hoc chain that no permission rule can safely allow-list.
#
# Usage:
#   mutation-cycle.sh [--cd <dir>] [--hashes <manifest>] <label> <leanncd-dir> \
#     <file> <old-string> <new-string> <lake-target>...
#
# --cd <dir>       change directory to <dir> before resolving anything else below --
#                   equivalent to prefixing the whole command with `cd <dir> &&`, but
#                   self-contained so one fixed permission rule covers every worktree
#                   instead of needing a literal `cd <worktree> &&`-anchored rule per
#                   worktree. Must come first if given.
# <label>          short name printed in the banner lines, e.g. 'M6b (source f32 guard)'
# --hashes <path>  optional `shasum -c` manifest, resolved relative to <leanncd-dir>
#                  (matching `file`'s own resolution) and checked after the mutation
#                  is restored; the step is skipped if this flag is omitted
# <leanncd-dir>    absolute, or relative to <dir> if --cd was given
# <file> <old-string> <new-string> <lake-target>...  passed straight through to
#   mutate-and-build.sh, then <lake-target>... is reused for the restored rebuild
#
# Exits 0 only if ALL of: the mutation reached Lake and broke the build,
# the restore-hash check (if given) passed, and the restored rebuild of the same
# targets passed. Setup/refusal failures use exit 125 and fail the cycle. A mutation
# that did NOT break the build is reported as a real finding (the fixture may not
# cover it), not silently treated as fine.
#
# Env MUTATION_CONTROL=each|end (default each; set by mutation-manifest.sh --control). With `end`
# the per-entry RESTORED BUILD is skipped when the mutated build FAILED and the restore-hash check
# passed (SUMMARY shows restored_build_exit=deferred; PASS then needs only the hash check). The
# caller must then run ONE control build of the targets after its last entry: this script alone
# does not prove the restored tree builds. A mutant that built green (status 0) still rebuilds.
# Env MUTATION_LOG (see mutate-and-build.sh) is passed through.

set -euo pipefail

script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" >/dev/null 2>&1 && pwd)

if [[ "${1:-}" == "--cd" ]]; then
  cd -- "$2"
  shift 2
fi

hashes=""
if [[ "${1:-}" == "--hashes" ]]; then
  hashes=$2
  shift 2
fi

if [[ $# -lt 6 ]]; then
  sed -n '2,25p' "$0"
  exit 125
fi

label=$1 leanncd_dir=$2 file=$3 old=$4 new=$5
shift 5
targets=("$@")

control=${MUTATION_CONTROL:-each}
if [[ "$control" != "each" && "$control" != "end" ]]; then
  echo "error: MUTATION_CONTROL must be 'each' or 'end', got '$control'" >&2
  exit 125
fi

echo "=== $label MUTATE ==="
set +e
bash "$script_dir/mutate-and-build.sh" "$leanncd_dir" "$file" "$old" "$new" "${targets[@]}"
mutation_status=$?
set -e
echo "=== $label MUTATE exit=$mutation_status ==="

if [[ "$mutation_status" -eq 125 ]]; then
  echo "$label: ERROR - mutation setup was refused before Lake ran" >&2
  echo "=== $label SUMMARY: mutation_exit=$mutation_status restore_hash_exit=skipped restored_build_exit=skipped ==="
  echo "$label: FAIL"
  exit 1
fi

hash_status=0
if [[ -n "$hashes" ]]; then
  echo "=== $label RESTORE CHECK ==="
  set +e
  (cd -- "$leanncd_dir" && shasum -c "$hashes")
  hash_status=$?
  set -e
fi

if [[ "$control" == "end" && "$mutation_status" -ne 0 && "$hash_status" -eq 0 ]]; then
  # The mutated build FAILED and the restored file is byte-identical, so the restored rebuild is
  # redundant per entry (Lake is content-addressed); the caller runs one control build at the end.
  # A green mutant (status 0) never takes this branch: it still rebuilds below.
  echo "=== $label RESTORED BUILD skipped (--control end) ==="
  restored_build_status=deferred
else
  echo "=== $label RESTORED BUILD ==="
  restored_log=$(mktemp)
  set +e
  (cd -- "$leanncd_dir" && "$HOME/.elan/bin/lake" build "${targets[@]}") > "$restored_log" 2>&1
  restored_build_status=$?
  set -e
  tail -5 "$restored_log"
  rm -f "$restored_log"
fi

echo "=== $label SUMMARY: mutation_exit=$mutation_status restore_hash_exit=$hash_status restored_build_exit=$restored_build_status ==="

if [[ "$mutation_status" -eq 0 ]]; then
  echo "$label: WARNING - mutation did not break the build; fixture may not cover it" >&2
fi

if [[ "$mutation_status" -ne 0 && "$mutation_status" -ne 125 &&
      "$hash_status" -eq 0 && ( "$restored_build_status" == 0 || "$restored_build_status" == deferred ) ]]; then
  echo "$label: PASS"
  exit 0
fi
echo "$label: FAIL"
exit 1
