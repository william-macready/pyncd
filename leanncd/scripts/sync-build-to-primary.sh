#!/usr/bin/env bash
# After a slice's branch has been merged into main (and BEFORE removing its worktree), copy the worktree's
# built project output into the primary checkout so the next worktree starts warm.
#
# Why: the pre-merge-commit gate skips its rebuild when full-build.sh already verified the merged tree, so
# the primary checkout's `leanncd/.lake/build` is otherwise only ever updated by a gate build. A new worktree
# is rsynced from the primary (prepare-worktree.sh) and would then recompile everything main changed since
# the primary was last built (15-40 minutes after a change to a low-level module such as Structural/Ast).
#
# Safe by construction: lake decides what to rebuild from content hashes, so copied artifacts that do not
# match the primary's sources are simply rebuilt. The copy is skipped unless the worktree's HEAD tree is
# EXACTLY the primary's current HEAD tree and the worktree has no uncommitted changes under leanncd. It does
# not require a green build: a partial build only yields fewer warm modules, never a wrong one.
#
# Usage: sync-build-to-primary.sh <worktree>/leanncd        (run after the merge, before `worktree remove`)
# Exit 0 when it copied or deliberately skipped; non-zero only for a usage error.
set -uo pipefail

[[ $# -eq 1 ]] || { sed -n '2,15p' "$0"; exit 2; }
wt_leanncd=$(cd "$1" 2>/dev/null && pwd -P) || { echo "sync-build-to-primary: no such directory: $1" >&2; exit 2; }
[[ -f "$wt_leanncd/lakefile.toml" ]] || { echo "sync-build-to-primary: $wt_leanncd is not a leanncd checkout" >&2; exit 2; }

wt=$(dirname "$wt_leanncd")
common=$(git -C "$wt" rev-parse --path-format=absolute --git-common-dir) || exit 2
primary=$(dirname "$common")
[[ "$wt" != "$primary" ]] || { echo "sync-build-to-primary: $wt is the primary checkout; nothing to do"; exit 0; }

wt_tree=$(git -C "$wt" rev-parse 'HEAD^{tree}')
primary_tree=$(git -C "$primary" rev-parse 'HEAD^{tree}')
if [[ "$wt_tree" != "$primary_tree" ]]; then
  echo "sync-build-to-primary: skipped: the worktree's tree ($wt_tree) is not the primary's HEAD tree ($primary_tree); merge first"
  exit 0
fi
if git -C "$wt" status --porcelain --untracked-files=no -- leanncd | grep -q .; then
  echo "sync-build-to-primary: skipped: the worktree has uncommitted changes under leanncd (revert or commit them first)"
  exit 0
fi
# Only a BUILD in the primary blocks the copy. The editor's long-lived Lean server (`lake serve`) has the
# primary's path in its command line and working directory too; matching on the path alone made this
# script skip on every run, so the next worktree was always prepared from a cold cache.
primary_busy() {
  # a repository script or golden driver running from the primary (this script excluded)
  # (captured, not piped into `grep -q`: an early exit would SIGPIPE a stage and, under pipefail, read as "idle")
  local hits
  hits=$(ps -axo args= | grep -F -e "$primary/leanncd/scripts/" -e "$primary/leanncd/golden/" \
      | grep -Fv -e sync-build-to-primary -e "grep " || true)
  [[ -z "$hits" ]] || return 0
  # a bare `lake build` whose working directory is inside the primary's leanncd
  local pid cwd
  for pid in $(pgrep -f '(^|/)lake build' 2>/dev/null); do
    cwd=$(lsof -a -d cwd -p "$pid" -Fn 2>/dev/null | sed -n 's/^n//p')
    case "$cwd" in "$primary/leanncd"|"$primary/leanncd/"*) return 0 ;; esac
  done
  return 1
}
if primary_busy; then
  echo "sync-build-to-primary: skipped: a build or script is running in $primary/leanncd"
  exit 0
fi
[[ -d "$wt_leanncd/.lake/build" ]] || { echo "sync-build-to-primary: skipped: $wt_leanncd/.lake/build does not exist"; exit 0; }

mkdir -p "$primary/leanncd/.lake/build"
rsync -a "$wt_leanncd/.lake/build/" "$primary/leanncd/.lake/build/" || { echo "sync-build-to-primary: rsync failed" >&2; exit 1; }
n=$(find "$primary/leanncd/.lake/build" -name '*.olean' 2>/dev/null | wc -l | tr -d ' ')
echo "sync-build-to-primary: copied the verified build of tree $wt_tree into $primary/leanncd/.lake/build ($n oleans)"
