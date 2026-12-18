#!/usr/bin/env bash
# Undo what the IDE's Lean server can do to a worktree while its .lake is still being synced.
#
# The race: the editor runs `lake setup-file` on a file of the new worktree. If a package directory under
# leanncd/.lake/packages exists WITHOUT its own `.git` (the window while prepare-worktree.sh rsyncs), git walks
# up to the worktree's own repository, and lake then "fixes" that repository: it rewrites `origin` to the
# package's URL, imports the package's tags, and `git checkout --detach`es the package's revision, which
# detaches the worktree's HEAD and can empty its checkout. Seen three times (C5, C6, C7).
#
# prepare-worktree.sh records the expected state in <git-dir>/prep-snapshot and <git-dir>/prep-tags and runs
# this at its end. Run it again by hand whenever `git status --branch` shows a detached HEAD, an emptied
# tree, or `git remote -v` shows a URL that is not this repository's.
#
# Usage: repair-worktree-race.sh [<worktree>]        (default: the current directory)
# Exit 0 = clean or repaired; 2 = usage error or no snapshot; 1 = a repair failed (read the output).
set -uo pipefail

WT=$(cd "${1:-.}" 2>/dev/null && pwd -P) || { echo "repair-worktree-race: no such directory" >&2; exit 2; }
GD=$(git -C "$WT" rev-parse --absolute-git-dir 2>/dev/null) || { echo "repair-worktree-race: not a git worktree: $WT" >&2; exit 2; }
SNAP="$GD/prep-snapshot"
TAGS="$GD/prep-tags"
[[ -f "$SNAP" && -f "$TAGS" ]] || { echo "repair-worktree-race: no snapshot in $GD (prepare-worktree.sh writes it)" >&2; exit 2; }

want() { sed -n "s/^$1=//p" "$SNAP" | head -n 1; }
git_wt() { git -C "$WT" "$@"; }

FIXED=0
FAILED=0

want_branch=$(want branch)
want_origin=$(want origin)
want_promisor=$(want promisor)
want_filter=$(want partialclonefilter)

# 1. HEAD back on the slice branch (this also restores a checkout that the race emptied).
if [[ -n "$want_branch" ]]; then
  now_branch=$(git_wt branch --show-current)
  if [[ "$now_branch" != "$want_branch" ]]; then
    if git_wt checkout "$want_branch" >/dev/null 2>&1; then
      echo "repair-worktree-race: HEAD was '${now_branch:-<detached>}', checked out $want_branch"; FIXED=1
    else
      echo "repair-worktree-race: could not check out $want_branch (uncommitted changes in the way?)" >&2; FAILED=1
    fi
  fi
fi

# 1b. Files the race deleted from the checkout: `checkout <branch>` only moves HEAD, so put back every tracked
# file that is missing. Only MISSING files are restored; a modified file is never overwritten.
missing=$(git_wt ls-files --deleted | head -n 1)
if [[ -n "$missing" ]]; then
  n=$(git_wt ls-files --deleted | wc -l | tr -d ' ')
  if git_wt ls-files --deleted -z | (cd "$WT" && xargs -0 git checkout --); then
    echo "repair-worktree-race: restored $n tracked file(s) missing from the checkout"; FIXED=1
  else
    echo "repair-worktree-race: could not restore the missing files" >&2; FAILED=1
  fi
fi

# 2. origin URL.
if [[ -n "$want_origin" ]]; then
  now_origin=$(git_wt remote get-url origin 2>/dev/null || true)
  if [[ "$now_origin" != "$want_origin" ]]; then
    if git_wt remote set-url origin "$want_origin"; then
      echo "repair-worktree-race: origin was '$now_origin', reset to $want_origin"; FIXED=1
    else
      FAILED=1
    fi
  fi
fi

# 3. partial-clone settings (lake marks the remote a promisor with a tree:0 filter).
restore_cfg() {  # $1 = key, $2 = wanted value ('' = unset)
  local now; now=$(git_wt config --get "remote.origin.$1" 2>/dev/null || true)
  if [[ "$now" != "$2" ]]; then
    if [[ -z "$2" ]]; then git_wt config --unset "remote.origin.$1"; else git_wt config "remote.origin.$1" "$2"; fi
    echo "repair-worktree-race: remote.origin.$1 was '$now', reset to '$2'"; FIXED=1
  fi
}
restore_cfg promisor "$want_promisor"
restore_cfg partialclonefilter "$want_filter"

# 4. imported tags: delete a tag that was not there when the worktree was prepared AND points at a commit no
# local branch contains. The race imports other repositories' tags (foreign commits, on no branch of ours);
# a checkpoint tag the slice made itself points into our own history and is kept.
extra=()
while read -r t; do
  [[ -z "$t" ]] && continue
  grep -qxF -- "$t" "$TAGS" && continue
  [[ -z "$(git_wt branch --contains "$t^{commit}" 2>/dev/null)" ]] && extra+=("$t")
done < <(git_wt tag --list)
if (( ${#extra[@]} > 0 )); then
  for ((i = 0; i < ${#extra[@]}; i += 100)); do git_wt tag -d "${extra[@]:i:100}" >/dev/null; done
  echo "repair-worktree-race: deleted ${#extra[@]} foreign tag(s) imported since prepare (e.g. ${extra[0]})"; FIXED=1
fi

if (( FAILED )); then exit 1; fi
(( FIXED )) || echo "repair-worktree-race: clean (branch, origin, partial-clone config and tags as prepared)"
exit 0
