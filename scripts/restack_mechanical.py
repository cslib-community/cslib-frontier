#!/usr/bin/env python3
"""Restack a pull request whose only conflicts with `main` are in generated files.

Usage: python3 scripts/restack_mechanical.py PR --approved-head SHA [--approved-base REF]
                                             [--dry-run | --push] [--allow-clean]
       python3 scripts/restack_mechanical.py --driver-assumptions BASE OURS THEIRS
       python3 scripts/restack_mechanical.py --driver-witnesses BASE OURS THEIRS

GitHub ignores the local `leanagg`, `bibkeys`, `sourcesmd`, `assumptionsmd` and `witnessesjson`
merge drivers (`.gitattributes`), so the merge queue ejects a PR when `main` adds lines next to
the PR's in the `mk_all` aggregates (`CslibFrontier.lean`, `CslibFrontierResults.lean`), in
`references.bib`, in `manual/sources.md`, in
`manual/programs-crypto-and-probability/assumptions.md`, or in
`scripts/reduction_witnesses_baseline.json`. This script makes that restack one command. It runs
no code from the PR: only Git, this script and `origin/main`'s scripts. After fetching
`origin/main` and the PR head, it

1. accepts an exact match with the approved commit, or runs `origin/main`'s
   `scripts/check_restack.py APPROVED HEAD` (with `--approved-base`) from a temporary checkout of
   `origin/main` to check an earlier restack; labels this as the approval pre-check and refuses
   any other change;
2. lists the paths on which the head conflicts with `origin/main` under a plain text merge, as on
   GitHub, and refuses unless every one is an aggregate, `references.bib`, `manual/sources.md`,
   `manual/programs-crypto-and-probability/assumptions.md` or
   `scripts/reduction_witnesses_baseline.json` (`--allow-clean` also restacks a PR with no
   conflict, for a lower PR that landed or a fix on `main` it needs);
3. merges `origin/main` into the head with `git merge-tree` from the temporary checkout, using
   the drivers for that merge only: `origin/main`'s `scripts/resolve_aggregate_conflict.py`,
   `scripts/resolve_bib_conflict.py`, `scripts/resolve_sources_conflict.py`, and this script's
   `--driver-assumptions` and `--driver-witnesses` modes, assigned by `origin/main`'s
   `.gitattributes`. Any conflict that its driver refuses (conflicting edits, deleted entries,
   structural mismatches or malformed schema) is refused;
4. writes each aggregate exactly as `lake exe mk_all` would for the merged tree, as
   `check_restack.py` derives it (from `lakefile.toml` and the module files, without running
   Lake), and commits the merge with `git commit-tree`, so no hook runs and no ref changes. CI's
   `lake exe mk_all --check` still pins the aggregates;
5. runs `origin/main`'s `scripts/check_restack.py APPROVED NEW` from that checkout, as AGENTS.md
   ("Restacks") requires, and prints its output;
6. with `--push`, and only when that check passes, pushes the merge to the PR's head branch, and
   only if the branch still points at the head it merged: the head GitHub reported must be the
   one fetched, `git ls-remote` must still show it, and the push carries
   `--force-with-lease=<branch>:<head>`. The new head is a merge commit whose first parent is the
   old head, so the push is a fast-forward; history is never rewritten.

The default is `--dry-run`: everything except the push. Apart from fetching `origin/main` into
`refs/remotes/origin/main`, a dry run leaves the caller's checkout and every local and remote
branch as they were; other fetches write only the temporary checkout's `FETCH_HEAD`, and the
merge commit exists only as an unreferenced object. The script never queues a PR and never posts
on GitHub: it prints the check's result line and the `scripts/queue_pr.py` command to run once CI
passes at the new head, and the caller decides what to post and who queues ("Approve and queue"
in AGENTS.md). A fork's branch needs "Allow edits by maintainers".

Exit status: 0 when the restack is done (pushed, or ready to push in a dry run) or not needed;
1 when it is refused or a check reports differences (nothing is pushed); 2 on a usage, `gh` or
Git error. Requires Git 2.42 or later and an authenticated `gh`.
"""

from __future__ import annotations

import argparse
from collections.abc import Callable
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import TypeVar

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_restack as cr  # noqa: E402

REPOSITORY = "cslib-community/cslib-frontier"
BIB = "references.bib"
SOURCES = "manual/sources.md"
ASSUMPTIONS = "manual/programs-crypto-and-probability/assumptions.md"
WITNESSES = "scripts/reduction_witnesses_baseline.json"
# The only paths whose conflicts this script resolves.
GENERATED = frozenset((*cr.AGGREGATES, BIB, SOURCES, ASSUMPTIONS, WITNESSES))
PR_FIELDS = ("number", "state", "baseRefName", "headRefName", "headRefOid", "isCrossRepository",
             "headRepositoryOwner", "headRepository", "maintainerCanModify")

ASSUMPTIONS_HEADER = ["Assumption", "Status", "Source definition", "Deviations or relation",
                      "Nonvacuity"]
ASSUMPTIONS_STATUSES = frozenset({"standard", "novel", "vocabulary"})
ASSUMPTIONS_CODE = re.compile(r"`([^`]+)`")
FENCE_RE = re.compile(r"^[ \t]{0,3}(`{3,}|~{3,})")

WITNESS_KINDS = frozenset({"gap", "via_certified_program", "exempt"})
WITNESS_VIA = "via_certified_program"
WITNESS_VIA_FIELDS = ("program", "certificate", "equality", "headline")
WITNESS_EQUALITY_MODULE = "equality_module"
WITNESS_SCOPE, WITNESS_INSTANCE, WITNESS_CONSUMERS = "scope", "instance", "consumers"
WITNESS_TAGS = frozenset({"headline", "concrete", "reduction"})
WITNESS_FIELDS = {
    "gap": ("module", "kind", "why"),
    "exempt": ("module", "kind", "why"),
    WITNESS_VIA: ("module", "kind", "program", "certificate", "equality",
                  WITNESS_EQUALITY_MODULE, "headline", WITNESS_SCOPE, WITNESS_CONSUMERS, "why"),
}
WITNESS_OPTIONAL = frozenset({WITNESS_EQUALITY_MODULE, WITNESS_SCOPE, WITNESS_CONSUMERS})
T = TypeVar("T")


class Refused(Exception):
    """The restack is not mechanical, or not safe to publish; nothing is pushed."""


class Refusal(Exception):
    """A structured file merge cannot decide; a person resolves the conflict."""


def _pick(label: str, base: T | None, ours: T | None, theirs: T | None) -> T | None:
    """Three-way choice: a one-sided change wins; identical changes agree."""
    if ours == theirs or theirs == base:
        return ours
    if ours == base:
        return theirs
    raise Refusal(f"both sides changed {label} differently")


def _cells(line: str) -> list[str]:
    """The cells of a Markdown table row, splitting at `|` outside code spans."""
    out_cells, current, code = [], "", False
    for ch in line.strip().strip("|"):
        if ch == "`":
            code = not code
        if ch == "|" and not code:
            out_cells.append(current.strip())
            current = ""
        else:
            current += ch
    return out_cells + [current.strip()]


def _is_assumptions_separator(line: str) -> bool:
    s = line.strip()
    if not (s.startswith("|") and s.endswith("|")):
        return False
    if not set(s.replace("|", "").strip()) <= set("-: "):
        return False
    cols = _cells(s)
    return len(cols) == len(ASSUMPTIONS_HEADER) and all("-" in col for col in cols)


def _parse_assumption_row(line: str, number: int, side: str) -> tuple[str, str]:
    stripped = line.strip()
    if not (stripped.startswith("|") and stripped.endswith("|")):
        raise Refusal(f"{ASSUMPTIONS} ({side}) line {number}: malformed table row")
    row = _cells(stripped)
    if len(row) != len(ASSUMPTIONS_HEADER):
        raise Refusal(f"{ASSUMPTIONS} ({side}) line {number}: expected "
                      f"{len(ASSUMPTIONS_HEADER)} cells, found {len(row)}")
    names = ASSUMPTIONS_CODE.findall(row[0])
    if len(names) != 1:
        raise Refusal(f"{ASSUMPTIONS} ({side}) line {number}: first cell must name one "
                      "declaration in backticks")
    status = row[1].strip().lower()
    if status not in ASSUMPTIONS_STATUSES:
        raise Refusal(f"{ASSUMPTIONS} ({side}) line {number}: invalid status {row[1]!r}")
    key = names[0] if names[0].startswith("Cslib.") else "Cslib.Crypto." + names[0]
    return key, line


def _parse_assumptions(text: str, side: str
                       ) -> tuple[list[list[str]], list[tuple[str, str, list[tuple[str, str]]]]]:
    """Split `assumptions.md` into non-table line chunks and validated inventory tables."""
    if "\r" in text:
        raise Refusal(f"{ASSUMPTIONS} ({side}) contains carriage returns")
    if text and not text.endswith("\n"):
        raise Refusal(f"{ASSUMPTIONS} ({side}) does not end with a newline")
    lines = text.split("\n")[:-1]
    chunks: list[list[str]] = []
    tables: list[tuple[str, str, list[tuple[str, str]]]] = []
    seen: set[str] = set()
    chunk: list[str] = []
    fence: tuple[str, int] | None = None
    i = 0
    while i < len(lines):
        line = lines[i]
        if fence is not None:
            m = FENCE_RE.match(line)
            if m and m.group(1)[0] == fence[0] and len(m.group(1)) >= fence[1] and not line[m.end():].strip():
                fence = None
            chunk.append(line)
            i += 1
            continue
        m = FENCE_RE.match(line)
        if m and (m.group(1)[0] == "~" or "`" not in line[m.end():]):
            fence = (m.group(1)[0], len(m.group(1)))
            chunk.append(line)
            i += 1
            continue
        if line.lstrip().startswith("|"):
            if _cells(line) != ASSUMPTIONS_HEADER:
                raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: unexpected pipe line outside "
                              "an inventory table")
            stripped = line.strip()
            if not (stripped.startswith("|") and stripped.endswith("|")):
                raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: malformed table header")
            if i + 1 >= len(lines) or not _is_assumptions_separator(lines[i + 1]):
                raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: missing or malformed table "
                              "separator")
            chunks.append(chunk)
            chunk = []
            header, sep = line, lines[i + 1]
            i += 2
            rows: list[tuple[str, str]] = []
            while i < len(lines) and lines[i].lstrip().startswith("|"):
                if _cells(lines[i]) == ASSUMPTIONS_HEADER or _is_assumptions_separator(lines[i]):
                    raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: unexpected header or "
                                  "separator inside table")
                key, raw = _parse_assumption_row(lines[i], i + 1, side)
                if key in seen:
                    raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: duplicate assumption "
                                  f"`{key}`")
                seen.add(key)
                rows.append((key, raw))
                i += 1
            tables.append((header, sep, rows))
            continue
        chunk.append(line)
        i += 1
    chunks.append(chunk)
    return chunks, tables


def _partition_by_base(base_keys: list[str], side_keys: list[str], side: str, label: str
                       ) -> list[list[str]]:
    """Verify `side_keys` retains every `base_keys` entry in order and return the gap insertions."""
    base_set = set(base_keys)
    kept = [key for key in side_keys if key in base_set]
    if kept != base_keys:
        missing = [key for key in base_keys if key not in set(kept)]
        if missing:
            raise Refusal(f"{ASSUMPTIONS} ({side}) deleted or moved `{missing[0]}` in {label}")
        raise Refusal(f"{ASSUMPTIONS} ({side}) reordered existing rows in {label}")
    gaps: list[list[str]] = [[] for _ in range(len(base_keys) + 1)]
    pos = 0
    for key in side_keys:
        if pos < len(base_keys) and key == base_keys[pos]:
            pos += 1
        else:
            gaps[pos].append(key)
    return gaps


def _interleave_keys(ours: list[str], theirs: list[str], label: str) -> list[str]:
    """Symmetrically interleave two disjoint insertion runs in key order."""
    overlap = sorted(set(ours) & set(theirs))
    if overlap:
        raise Refusal(f"both sides inserted `{overlap[0]}` in {label}")
    merged: list[str] = []
    i = j = 0
    while i < len(ours) and j < len(theirs):
        if ours[i] < theirs[j]:
            merged.append(ours[i])
            i += 1
        else:
            merged.append(theirs[j])
            j += 1
    return merged + ours[i:] + theirs[j:]


def merge_assumptions(base: str, ours: str, theirs: str) -> str:
    """Three-way merge of `assumptions.md` inventory tables, failing closed on any conflict,
    structural mismatch, deletion, reordering, or malformed row."""
    (b_chunks, b_tables), (o_chunks, o_tables), (t_chunks, t_tables) = (
        _parse_assumptions(text, side)
        for text, side in ((base, "base"), (ours, "ours"), (theirs, "theirs"))
    )
    if len(o_tables) != len(b_tables) or len(t_tables) != len(b_tables):
        raise Refusal(f"{ASSUMPTIONS}: inventory table count changed across sides")
    out_lines: list[str] = []
    seen_global: set[str] = set()
    for idx, (b_table, o_table, t_table) in enumerate(zip(b_tables, o_tables, t_tables)):
        chunk = _pick(f"section {idx}", b_chunks[idx], o_chunks[idx], t_chunks[idx])
        assert chunk is not None
        out_lines.extend(chunk)
        b_header, b_sep, b_rows = b_table
        o_header, o_sep, o_rows = o_table
        t_header, t_sep, t_rows = t_table
        if (o_header, o_sep) != (b_header, b_sep) or (t_header, t_sep) != (b_header, b_sep):
            raise Refusal(f"{ASSUMPTIONS}: table {idx + 1} header or separator changed")
        out_lines.extend((b_header, b_sep))
        b_keys = [k for k, _ in b_rows]
        o_keys = [k for k, _ in o_rows]
        t_keys = [k for k, _ in t_rows]
        o_gaps = _partition_by_base(b_keys, o_keys, "ours", f"table {idx + 1}")
        t_gaps = _partition_by_base(b_keys, t_keys, "theirs", f"table {idx + 1}")
        merged_keys: list[str] = []
        for gap_idx in range(len(b_keys) + 1):
            og, tg = o_gaps[gap_idx], t_gaps[gap_idx]
            if not tg or og == tg:
                merged_keys.extend(og)
            elif not og:
                merged_keys.extend(tg)
            else:
                merged_keys.extend(_interleave_keys(og, tg, f"table {idx + 1}"))
            if gap_idx < len(b_keys):
                merged_keys.append(b_keys[gap_idx])
        b_map, o_map, t_map = dict(b_rows), dict(o_rows), dict(t_rows)
        for key in merged_keys:
            if key in seen_global:
                raise Refusal(f"{ASSUMPTIONS}: `{key}` appears more than once after merge")
            seen_global.add(key)
            row = _pick(f"row `{key}`", b_map.get(key), o_map.get(key), t_map.get(key))
            if row is None:
                raise Refusal(f"{ASSUMPTIONS}: row `{key}` is missing")
            out_lines.append(row)
    tail = _pick("trailing section", b_chunks[-1], o_chunks[-1], t_chunks[-1])
    assert tail is not None
    out_lines.extend(tail)
    result = "\n".join(out_lines) + ("\n" if out_lines else "")
    _parse_assumptions(result, "merged")
    return result


def _valid_witness_entry(value: object) -> bool:
    if not isinstance(value, dict) or value.get("kind") not in WITNESS_KINDS:
        return False
    fields = set(WITNESS_FIELDS[value["kind"]])
    consumers = value.get(WITNESS_CONSUMERS, {})
    return (
        fields - WITNESS_OPTIONAL <= set(value) <= fields
        and (WITNESS_SCOPE in value) == (WITNESS_CONSUMERS in value)
        and all(isinstance(v, str) for f, v in value.items() if f != WITNESS_CONSUMERS)
        and bool(value["module"].strip())
        and all(value[f].strip() for f in (*WITNESS_VIA_FIELDS, WITNESS_EQUALITY_MODULE)
                if f in value)
        and value.get(WITNESS_SCOPE, WITNESS_INSTANCE) == WITNESS_INSTANCE
        and isinstance(consumers, dict)
        and all(isinstance(n, str) and n.strip() and t in WITNESS_TAGS
                for n, t in consumers.items())
    )


def _normalize_witness_entry(entry: dict) -> dict:
    def field_value(field: str) -> object:
        return dict(sorted(entry[field].items())) if field == WITNESS_CONSUMERS else entry[field]

    return {field: field_value(field) for field in WITNESS_FIELDS[entry["kind"]] if field in entry}


def _parse_witnesses(text: str, side: str) -> dict[str, dict]:
    """Parse and strictly validate `reduction_witnesses_baseline.json`."""
    if "\r" in text:
        raise Refusal(f"{WITNESSES} ({side}) contains carriage returns")
    if text and not text.endswith("\n"):
        raise Refusal(f"{WITNESSES} ({side}) does not end with a newline")

    def no_dup_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
        obj: dict[str, object] = {}
        for k, v in pairs:
            if k in obj:
                raise Refusal(f"{WITNESSES} ({side}) has duplicate JSON key `{k}`")
            obj[k] = v
        return obj

    try:
        data = json.loads(text, object_pairs_hook=no_dup_pairs)
    except json.JSONDecodeError as err:
        raise Refusal(f"{WITNESSES} ({side}) is invalid JSON: {err}") from err
    if not isinstance(data, dict):
        raise Refusal(f"{WITNESSES} ({side}) must be a JSON object")
    out_entries: dict[str, dict] = {}
    for name, value in data.items():
        if not isinstance(name, str) or not name.strip():
            raise Refusal(f"{WITNESSES} ({side}) has a blank reduction key")
        if not _valid_witness_entry(value):
            raise Refusal(f"{WITNESSES} ({side}) has malformed entry `{name}`")
        out_entries[name] = _normalize_witness_entry(value)
    return out_entries


def _format_witnesses(entries: dict[str, dict]) -> str:
    order = sorted(entries, key=lambda n: (entries[n]["module"], n))
    lines = [
        f" {json.dumps(name, ensure_ascii=False)}: "
        + json.dumps(_normalize_witness_entry(entries[name]), ensure_ascii=False)
        for name in order
    ]
    return "{\n" + ",\n".join(lines) + ("\n" if lines else "") + "}\n"


def merge_witnesses(base: str, ours: str, theirs: str) -> str:
    """Three-way merge of `reduction_witnesses_baseline.json`, failing closed on deleted
    entries, conflicting edits on the same key, or malformed schema."""
    b_map = _parse_witnesses(base, "base")
    o_map = _parse_witnesses(ours, "ours")
    t_map = _parse_witnesses(theirs, "theirs")
    deleted = sorted(k for k in b_map if k not in o_map or k not in t_map)
    if deleted:
        raise Refusal(f"{WITNESSES}: entry `{deleted[0]}` was deleted")
    merged: dict[str, dict] = {}
    for key in sorted(b_map.keys() | o_map.keys() | t_map.keys()):
        chosen = _pick(f"entry `{key}`", b_map.get(key), o_map.get(key), t_map.get(key))
        if chosen is None:
            raise Refusal(f"{WITNESSES}: entry `{key}` is missing")
        merged[key] = chosen
    result = _format_witnesses(merged)
    _parse_witnesses(result, "merged")
    return result


def _write_atomic(path: str, data: bytes) -> None:
    target = Path(path).resolve()
    fd, tmp = tempfile.mkstemp(dir=target.parent, prefix=f".{target.name}.")
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
        os.replace(tmp, target)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def run_driver(merger: Callable[[str, str, str], str],
               base_path: str, ours_path: str, theirs_path: str) -> int:
    """Git merge driver: write the structured merge to `ours_path`, else fall back to a text
    merge with conflict markers and exit 1 so Git fails closed."""
    try:
        texts = [Path(p).read_bytes().decode("utf-8") for p in (base_path, ours_path, theirs_path)]
        merged = merger(*texts).encode("utf-8")
        _write_atomic(ours_path, merged)
        return 0
    except Exception as err:  # noqa: BLE001 - every failure leaves a conflict
        print(f"restack_mechanical: {err}; leaving a text merge as a conflict", file=sys.stderr)
    merged_text = subprocess.run(
        ["git", "merge-file", "-p", "-L", "ours", "-L", "base", "-L", "theirs",
         ours_path, base_path, theirs_path],
        capture_output=True,
    )
    if 0 <= merged_text.returncode < 128:
        _write_atomic(ours_path, merged_text.stdout)
    return 1


def log(message: str) -> None:
    print(f"restack_mechanical: {message}", flush=True)


def git(root: Path, *args: str, ok: tuple[int, ...] = (0,)) -> subprocess.CompletedProcess[bytes]:
    return cr.git(root, *args, ok=ok)


def out(root: Path, *args: str) -> str:
    return cr.out(root, *args)


def git_input(root: Path, data: bytes, *args: str) -> str:
    """Run git on `data` as standard input; returns its stripped output."""
    result = subprocess.run(["git", "-C", str(root), *args], input=data, capture_output=True,
                            env=cr.environment())
    if result.returncode != 0:
        raise cr.GitError(f"git {' '.join(args)}: "
                          + result.stderr.decode("utf-8", "replace").strip())
    return result.stdout.decode().strip()


def pr_info(repository: str, number: int) -> dict:
    """The pull request's state and head, from `gh`."""
    try:
        result = subprocess.run(["gh", "pr", "view", str(number), "--repo", repository, "--json",
                                 ",".join(PR_FIELDS)], capture_output=True, text=True, check=True)
    except (OSError, subprocess.CalledProcessError) as error:
        raise cr.GitError(f"cannot read PR #{number} with gh: "
                          f"{getattr(error, 'stderr', '') or error}".strip()) from None
    return json.loads(result.stdout)


def push_target(root: Path, info: dict) -> str:
    """The remote to push the PR's branch to: `origin`, or the fork's URL.

    For cross-repo forks, matches `origin`'s GitHub SSH prefix (`git@github.com:` or
    `ssh://git@github.com/`) when configured, and otherwise defaults to HTTPS.
    """
    if not info["isCrossRepository"]:
        return "origin"
    if not info.get("maintainerCanModify"):
        raise Refused("the PR's branch is in a fork that does not allow edits by maintainers; "
                      "ask its author to restack it")
    owner, repo = info["headRepositoryOwner"]["login"], info["headRepository"]["name"]
    try:
        origin_url = out(root, "remote", "get-url", "--push", "origin")
    except cr.GitError:
        origin_url = ""
    for prefix in ("git@github.com:", "ssh://git@github.com/"):
        if origin_url.startswith(prefix):
            return f"{prefix}{owner}/{repo}.git"
    return f"https://github.com/{owner}/{repo}.git"


def plain_merge(root: Path, head: str, main: str) -> tuple[str, set[str]]:
    """Merge with ordinary text rules as on GitHub. Return the tree and conflicting paths."""
    empty = out(root, "hash-object", "-t", "tree", os.devnull)
    return cr.merge_tree(root, cr.replay_options(root, empty), head, main)


def driver_merge(root: Path, head: str, main: str, scripts: Path) -> str:
    """The tree of `main` merged into `head` with `origin/main`'s attributes and the resolvers in
    `scripts`; refuses when a path other than an aggregate is left conflicted."""
    tree, conflicts = cr.merge_tree(root, (f"--attr-source={main}", "-c",
                                           f"core.attributesFile={os.devnull}", *cr.MERGE_CONFIG,
                                           *cr.driver_config(root, scripts)), head, main)
    if conflicts - set(cr.AGGREGATES):
        raise Refused("the merge drivers left conflicts in "
                      + ", ".join(sorted(conflicts - set(cr.AGGREGATES)))
                      + " (a conflicting entry or structural change needs a person)")
    return tree


def write_aggregates(root: Path, tree: str, sides: tuple[str, str, str]) -> str:
    """`tree` with each aggregate replaced by what `lake exe mk_all` writes for it, as
    `check_restack` derives it; `sides` (merge base, `main`, head) settle the module style
    and import order."""
    entries = cr.tree_entries(root, tree)
    hash_order = cr.aggregate_hash_order(tuple(cr.commit_hash_order(root, side) for side in sides))
    try:
        roots = cr.library_roots(root, tree, entries)
        replaced = {}
        for path in cr.AGGREGATES:
            if path not in entries:
                continue
            if path not in roots or "/" in path:
                raise cr.Underivable("`lakefile.toml` names no library root that `mk_all` writes "
                                     "here")
            style, _ = cr.aggregate_style(tuple(cr.blob(root, side, path) for side in sides),
                                          cr.blob(root, tree, path) or b"")
            content = cr.canonical_aggregate(entries, *roots[path], style, hash_order=hash_order)
            replaced[path] = git_input(root, content, "hash-object", "-w", "--stdin")
    except cr.Underivable as error:
        raise Refused(f"cannot derive what `mk_all` writes: {error}") from None
    rows = []
    for row in git(root, "ls-tree", "-z", tree).stdout.split(b"\0"):
        if not row:
            continue
        info, name = row.split(b"\t", 1)
        path = name.decode("utf-8", "surrogateescape")
        if path in replaced:
            row = f"100644 blob {replaced[path]}\t{path}".encode()
        rows.append(row + b"\0")
    return git_input(root, b"".join(rows), "mktree", "-z")


def merge(root: Path, head: str, main: str, scripts: Path, branch: str) -> str:
    """Merge `main` into `head`, write the aggregates and commit; returns the merge commit."""
    tree = driver_merge(root, head, main, scripts)
    tree = write_aggregates(root, tree, (cr.merge_base(root, main, head), main, head))
    for path in (*cr.AGGREGATES, BIB, SOURCES, ASSUMPTIONS, WITNESSES):
        content = cr.blob(root, tree, path) or b""
        if any(cr.CONFLICT_MARKER.match(line) for line in content.splitlines()):
            raise Refused(f"{path} still has conflict markers")
    message = (f"Merge origin/main into {branch}\n\nRestacked with "
               "scripts/restack_mechanical.py: conflicts only in generated files.\n")
    new = git_input(root, message.encode(), "commit-tree", tree, "-p", head, "-p", main)
    if out(root, "rev-parse", f"{new}^1", f"{new}^2").split() != [head, main]:
        raise cr.GitError(f"the merge commit {new[:12]} does not have parents {head[:12]}, "
                          f"{main[:12]}")
    return new


def run_check(main_checkout: Path, approved: str, new: str, approved_base: str | None,
              *, approval_precheck: bool = False) -> int:
    """Run `origin/main`'s `check_restack.py` from its checkout and print its output."""
    command = [sys.executable, str(main_checkout / "scripts" / "check_restack.py"), approved, new]
    if approved_base:
        command += ["--approved-base", approved_base]
    result = subprocess.run(command, cwd=main_checkout, capture_output=True, text=True)
    output = (result.stdout + result.stderr).rstrip()
    if approval_precheck:
        for line in output.splitlines():
            log(f"approval pre-check: {line}")
    elif output:
        print(output, flush=True)
    return result.returncode


def remote_head(root: Path, remote: str, branch: str) -> str | None:
    listed = out(root, "ls-remote", "--heads", remote, f"refs/heads/{branch}")
    return listed.split()[0] if listed else None


def push(root: Path, remote: str, branch: str, old: str, new: str) -> None:
    """Push `new` to `branch` only if the remote branch still points at `old`."""
    if git(root, "merge-base", "--is-ancestor", old, new, ok=(0, 1)).returncode != 0:
        raise cr.GitError(f"{new[:12]} does not descend from {old[:12]}")
    current = remote_head(root, remote, branch)
    if current != old:
        raise Refused(f"{branch} now points at {(current or 'nothing')[:12]}, not the head "
                      f"{old[:12]} that was merged; rerun on the new head")
    result = git(root, "push", "--quiet", f"--force-with-lease=refs/heads/{branch}:{old}",
                 remote, f"{new}:refs/heads/{branch}", ok=(0, 1))
    if result.returncode != 0:
        raise Refused(f"the push to {branch} was refused (it may have moved): "
                      + result.stderr.decode("utf-8", "replace").strip())


def restack(args: argparse.Namespace, root: Path, tmp: Path) -> int:
    info = pr_info(args.repository, args.pr)
    number, branch, old = info["number"], info["headRefName"], info["headRefOid"]
    if info["state"] != "OPEN":
        raise Refused(f"PR #{number} is {info['state'].lower()}")
    if info["baseRefName"] != "main":
        raise Refused(f"PR #{number} is based on {info['baseRefName']}, not main; restack a "
                      "stacked PR once its lower PR has landed and GitHub retargets it")
    remote = push_target(root, info) if args.push else None
    cr.check_local_attributes(root)
    git(root, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "origin",
        "+refs/heads/main:refs/remotes/origin/main")
    main = cr.resolve(root, "origin/main")
    main_checkout = tmp / "main"
    git(root, "worktree", "add", "--quiet", "--detach", str(main_checkout), main)
    # FETCH_HEAD is per worktree, so these fetches write only the temporary checkout's.
    approved = cr.resolve(main_checkout, args.approved_head)
    git(main_checkout, "fetch", "--quiet", "--no-tags", "origin", f"refs/pull/{number}/head")
    head = out(main_checkout, "rev-parse", "FETCH_HEAD^{commit}")
    if head != old:
        raise Refused(f"GitHub reports head {old[:12]} but {head[:12]} was fetched; the PR moved "
                      "during the run, so rerun it")
    log(f"checking that PR #{number}'s head {head[:12]} is the approved change")
    if head == approved:
        # A stacked head need not yet contain the squash merge of its lower layer. Its exact
        # identity establishes this pre-check; the merged result still needs the replay below.
        log(f"approval pre-check: head exactly matches approved commit {approved[:12]}")
    elif run_check(main_checkout, approved, head, args.approved_base, approval_precheck=True) != 0:
        raise Refused(f"the head {head[:12]} is not the approved change {approved[:12]}, so it "
                      "needs review before a restack; nothing was merged")
    if git(root, "merge-base", "--is-ancestor", main, head, ok=(0, 1)).returncode == 0:
        log(f"PR #{number} already contains origin/main {main[:12]}; nothing to restack")
        return 0
    _, conflicts = plain_merge(root, head, main)
    if conflicts - GENERATED:
        raise Refused("conflicts with main outside generated files: "
                      + ", ".join(sorted(conflicts - GENERATED)) + "; restack it by hand")
    if not conflicts and not args.allow_clean:
        log(f"PR #{number} merges into main without conflicts, so the queue does not need a "
            "restack; pass --allow-clean to merge main anyway")
        return 0
    log(f"PR #{number} ({branch}, head {head[:12]}) conflicts with origin/main {main[:12]} in: "
        + (", ".join(sorted(conflicts)) or "nothing"))
    new = merge(main_checkout, head, main, main_checkout / "scripts", branch)
    log(f"merged: new head {new}")
    if run_check(main_checkout, approved, new, args.approved_base) != 0:
        raise Refused("check_restack.py did not pass, so nothing is pushed; review its output")
    queue = f"python3 scripts/queue_pr.py {number} {new}"
    if not args.push:
        log(f"dry run: nothing pushed. With --push it would push {new[:12]} to {branch} "
            f"(only while it still points at {old[:12]}); then, once CI passes there: {queue}")
        return 0
    push(root, remote, branch, old, new)
    log(f"pushed {new} to {branch}. Once CI passes at that head, the queueing reviewer runs "
        f"the check's command again and then: {queue}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    driver_mode = parser.add_mutually_exclusive_group()
    driver_mode.add_argument(
        "--driver-assumptions", nargs=3, metavar=("BASE", "OURS", "THEIRS"),
        help="run as the git merge driver for assumptions.md (%%O %%A %%B)",
    )
    driver_mode.add_argument(
        "--driver-witnesses", nargs=3, metavar=("BASE", "OURS", "THEIRS"),
        help="run as the git merge driver for reduction_witnesses_baseline.json (%%O %%A %%B)",
    )
    parser.add_argument("pr", nargs="?", type=int, help="the pull request number")
    parser.add_argument("--approved-head", help="the head the approval names")
    parser.add_argument("--approved-base",
                        help="passed to check_restack.py: the base of a stacked approved head")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", dest="push", action="store_false",
                      help="do everything except the push (the default)")
    mode.add_argument("--push", dest="push", action="store_true",
                      help="push the merge to the PR's branch if the check passes")
    parser.set_defaults(push=None)
    parser.add_argument("--allow-clean", action="store_true",
                        help="also restack a PR that does not conflict with main")
    parser.add_argument("--repository", default=REPOSITORY, help="GitHub OWNER/NAME")
    parser.add_argument("--repo", type=Path, default=Path.cwd(), help="a checkout of the clone")
    args = parser.parse_args(argv)
    if args.driver_assumptions or args.driver_witnesses:
        if (args.pr is not None or args.approved_head is not None
                or args.approved_base is not None or args.push is not None or args.allow_clean):
            parser.error("--driver-assumptions/--driver-witnesses take no PR restack options")
        if args.driver_assumptions:
            return run_driver(merge_assumptions, *args.driver_assumptions)
        return run_driver(merge_witnesses, *args.driver_witnesses)
    if args.pr is None or not args.approved_head:
        parser.error("PR and --approved-head are required")
    if args.push is None:
        args.push = False
    try:
        root = Path(out(args.repo, "rev-parse", "--show-toplevel"))
        if out(root, "rev-parse", "--is-shallow-repository") == "true":
            raise cr.GitError("the repository is shallow; run `git fetch --unshallow origin` first")
        with tempfile.TemporaryDirectory(prefix="restack-mechanical-") as name:
            main_checkout = Path(name) / "main"
            try:
                return restack(args, root, Path(name))
            finally:
                if main_checkout.exists():
                    try:
                        git(root, "worktree", "remove", "--force", str(main_checkout))
                    except cr.GitError as error:
                        log(f"warning: could not remove the temporary checkout: {error}")
    except Refused as refusal:
        log(f"refused: {refusal}")
        return 1
    except cr.GitError as error:
        log(f"error: {error}")
        return 2


if __name__ == "__main__":
    sys.exit(main())
