#!/usr/bin/env bash
# Install the tracked git hooks (scripts/git-hooks/*) into this repository's shared hooks directory by
# symlink, so edits to the tracked file take effect. Hooks are local: not pushed, not cloned.
# Usage: install-git-hooks.sh   (run from any checkout of the repository)
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
common=$(git -C "$HERE" rev-parse --path-format=absolute --git-common-dir)
mkdir -p "$common/hooks"
for h in "$HERE"/git-hooks/*; do
  name=$(basename "$h")
  chmod +x "$h"
  if [[ -e "$common/hooks/$name" && ! -L "$common/hooks/$name" ]]; then
    echo "refusing to overwrite existing non-symlink hook: $common/hooks/$name" >&2; exit 1
  fi
  ln -sfn "$h" "$common/hooks/$name"
  echo "installed $name -> $h"
done
