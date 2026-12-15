"""The registry of LIVE mutation manifests (refactor program D8, Stage A3).

`scripts/live-manifests.txt` lists, one `path | family` per line (paths relative to the repository root),
every mutation manifest that is still expected to run against evolving machinery. A manifest under `papers/`
that is not listed is HISTORY: frozen evidence of a closed slice, not gated, not seen by the impact selector.
(History is by omission, not by directory: hundreds of records, plans and patches cite these paths.)
"""
from __future__ import annotations

from pathlib import Path

REGISTRY = "leanncd/scripts/live-manifests.txt"


def load(repo: Path) -> list[tuple[str, str]] | None:
    """(path, family) for each live manifest, or None when the repository has no registry."""
    reg = repo / REGISTRY
    if not reg.exists():
        return None
    out: list[tuple[str, str]] = []
    for n, line in enumerate(reg.read_text().splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        path, sep, family = (s.strip() for s in line.partition("|"))
        if not sep or not family:
            raise SystemExit(f"{reg}:{n}: need 'path | family', got {line!r}")
        out.append((path, family))
    return out


def all_manifests(repo: Path) -> list[str]:
    return sorted(p.relative_to(repo).as_posix() for p in (repo / "papers").rglob("*mutations*.json"))
