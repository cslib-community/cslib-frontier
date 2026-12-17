#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Kernel-verified signature-preserving refactor certifier for `CslibFrontier/` modules.

Usage:
  # Compare two built `.olean` directories (e.g. base worktree vs PR worktree):
  python3 scripts/check_sig_unchanged.py --before-lib-dir BASE_LIB --after-lib-dir HEAD_LIB \\
      [--base origin/main | --modules Mod1 Mod2 ...] [--allow-added-lemmas] [--json]

  # Compare two saved JSON snapshots (pure Python, no Lean invocation):
  python3 scripts/check_sig_unchanged.py --before-snapshot before.json --after-snapshot after.json \\
      [--allow-added-lemmas] [--json]

  # Capture a snapshot of built modules to JSON:
  python3 scripts/check_sig_unchanged.py --snapshot-out snap.json [--lib-dir DIR] \\
      [--base origin/main | --modules Mod1 Mod2 ...]

  # Automatically compare modified `CslibFrontier/` modules against `--base` (building the base
  # modules in an isolated temporary detached worktree):
  python3 scripts/check_sig_unchanged.py --base origin/main [--build-after] [--allow-added-lemmas]

Extracts every public, non-internal declaration (`name`, `kind`, `exportedKind`, `reducibility`,
`levelParams`, pretty `type`, canonical `kernelType`, proof-erased `exposedBodyHash`, and
transitive `axioms`) from compiled `.olean` artifacts via `scripts/SigSnapshot.lean`.

Certification passes (exit 0) iff:
1. Zero existing public declarations were removed.
2. Every existing public declaration preserves its `kind`, `levelCount`, canonical `kernelType`
   (stripping `Expr.mdata` and binder display names, normalizing universe levels and positional
   universe parameter names, preserving `BinderInfo` and fully-qualified constants), and for
   definitions its `exportedKind`, `reducibility`, and (unless `--ignore-exposed-bodies`)
   proof-erased `exposedBodyHash`.
3. Every public declaration in the after-snapshot depends exclusively on standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`), and with `--strict-axioms` no existing
   declaration adds even a new standard axiom.
4. No new public declarations were added (unless `--allow-added-lemmas`, which permits added
   public `thm` declarations and lists them separately, or `--allow-added-public`, which permits
   any added public declaration with standard-only axioms and lists them separately).

Added `private` helpers, proof-body rewrites, and `import` privatization are always permitted
when all public signatures and axioms remain certified.

Exit codes: 0 when certified, 1 when certification fails, 2 on usage/git/build/environment errors.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
TOOL = Path(__file__).resolve().with_name("SigSnapshot.lean")
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
SCHEMA_VERSION = 1


class CertifierError(Exception):
    """Operational error (bad arguments, git failure, missing `.olean`, or Lean failure)."""


@dataclass(frozen=True)
class DeclSig:
    """Kernel-extracted public signature record for a single declaration."""

    module: str
    name: str
    kind: str
    exported_kind: str
    reducibility: str
    level_params: tuple[str, ...]
    level_count: int
    type_pp: str
    kernel_type: str
    exposed_body_hash: str
    axioms: tuple[str, ...]

    @property
    def key(self) -> tuple[str, str]:
        return (self.module, self.name)

    def to_dict(self) -> dict[str, Any]:
        return {
            "module": self.module,
            "name": self.name,
            "kind": self.kind,
            "exportedKind": self.exported_kind,
            "reducibility": self.reducibility,
            "levelParams": list(self.level_params),
            "levelCount": self.level_count,
            "type": self.type_pp,
            "kernelType": self.kernel_type,
            "exposedBodyHash": self.exposed_body_hash,
            "axioms": list(self.axioms),
        }

    @classmethod
    def from_dict(cls, row: dict[str, Any]) -> DeclSig:
        required = ("module", "name", "kind", "kernelType", "axioms")
        for field in required:
            if field not in row:
                raise CertifierError(f"snapshot declaration missing required field {field!r}")
        level_params = tuple(str(x) for x in row.get("levelParams", []))
        level_count = int(row.get("levelCount", len(level_params)))
        return cls(
            module=str(row["module"]),
            name=str(row["name"]),
            kind=str(row["kind"]),
            exported_kind=str(row.get("exportedKind", row["kind"])),
            reducibility=str(row.get("reducibility", "")),
            level_params=level_params,
            level_count=level_count,
            type_pp=str(row.get("type", row["kernelType"])),
            kernel_type=str(row["kernelType"]),
            exposed_body_hash=str(row.get("exposedBodyHash", "")),
            axioms=tuple(sorted(str(x) for x in row["axioms"])),
        )


@dataclass(frozen=True)
class Snapshot:
    """Complete public declaration snapshot for a set of Lean modules."""

    modules: tuple[str, ...]
    declarations: tuple[DeclSig, ...]

    def by_key(self) -> dict[tuple[str, str], DeclSig]:
        result: dict[tuple[str, str], DeclSig] = {}
        for decl in self.declarations:
            result[decl.key] = decl
        return result

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": SCHEMA_VERSION,
            "modules": list(self.modules),
            "declarations": [d.to_dict() for d in self.declarations],
        }

    @classmethod
    def from_dict(cls, payload: dict[str, Any]) -> Snapshot:
        if not isinstance(payload, dict):
            raise CertifierError("snapshot JSON must be an object")
        raw_decls = payload.get("declarations")
        if not isinstance(raw_decls, list):
            raise CertifierError("snapshot JSON missing 'declarations' list")
        decls = tuple(DeclSig.from_dict(item) for item in raw_decls)
        raw_mods = payload.get("modules")
        if isinstance(raw_mods, list):
            mods = tuple(sorted({str(m) for m in raw_mods}))
        else:
            mods = tuple(sorted({d.module for d in decls}))
        return cls(modules=mods, declarations=decls)


@dataclass(frozen=True)
class ModifiedDecl:
    """Difference details for an existing public declaration whose signature changed."""

    module: str
    name: str
    reasons: tuple[str, ...]
    before: DeclSig
    after: DeclSig

    def to_dict(self) -> dict[str, Any]:
        return {
            "module": self.module,
            "name": self.name,
            "reasons": list(self.reasons),
            "before": self.before.to_dict(),
            "after": self.after.to_dict(),
        }


@dataclass(frozen=True)
class AxiomIssue:
    """Non-standard axiom dependency found on a public declaration."""

    module: str
    name: str
    non_standard: tuple[str, ...]
    all_axioms: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class AxiomExpansion:
    """Standard axiom set growth on an existing public declaration."""

    module: str
    name: str
    before_axioms: tuple[str, ...]
    after_axioms: tuple[str, ...]
    added_axioms: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class ComparisonReport:
    """Deterministic comparison verdict between two snapshots."""

    certified: bool
    mode: str
    modules: tuple[str, ...]
    unchanged_count: int
    before_count: int
    after_count: int
    removed: tuple[DeclSig, ...]
    modified: tuple[ModifiedDecl, ...]
    added_allowed: tuple[DeclSig, ...]
    disallowed_added: tuple[DeclSig, ...]
    non_standard_axioms: tuple[AxiomIssue, ...]
    axiom_expansions: tuple[AxiomExpansion, ...]
    strict_axioms: bool
    ignore_exposed_bodies: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": SCHEMA_VERSION,
            "certified": self.certified,
            "mode": self.mode,
            "modules": list(self.modules),
            "strict_axioms": self.strict_axioms,
            "ignore_exposed_bodies": self.ignore_exposed_bodies,
            "counts": {
                "before": self.before_count,
                "after": self.after_count,
                "unchanged": self.unchanged_count,
                "removed": len(self.removed),
                "modified": len(self.modified),
                "added_allowed": len(self.added_allowed),
                "disallowed_added": len(self.disallowed_added),
                "non_standard_axioms": len(self.non_standard_axioms),
                "axiom_expansions": len(self.axiom_expansions),
            },
            "removed": [d.to_dict() for d in self.removed],
            "modified": [m.to_dict() for m in self.modified],
            "added_allowed": [d.to_dict() for d in self.added_allowed],
            "disallowed_added": [d.to_dict() for d in self.disallowed_added],
            "non_standard_axioms": [a.to_dict() for a in self.non_standard_axioms],
            "axiom_expansions": [e.to_dict() for e in self.axiom_expansions],
        }


def compare_snapshots(
    before: Snapshot,
    after: Snapshot,
    *,
    allow_added_lemmas: bool = False,
    allow_added_public: bool = False,
    strict_axioms: bool = False,
    ignore_exposed_bodies: bool = False,
) -> ComparisonReport:
    """Compare before/after public signature snapshots and certify preservation."""
    before_map = before.by_key()
    after_map = after.by_key()
    all_modules = tuple(sorted(set(before.modules) | set(after.modules)))

    removed: list[DeclSig] = []
    modified: list[ModifiedDecl] = []
    added_allowed: list[DeclSig] = []
    disallowed_added: list[DeclSig] = []
    non_standard_axioms: list[AxiomIssue] = []
    axiom_expansions: list[AxiomExpansion] = []
    unchanged_count = 0

    for key in sorted(before_map):
        b = before_map[key]
        a = after_map.get(key)
        if a is None:
            removed.append(b)
            continue
        reasons: list[str] = []
        if b.kind != a.kind:
            reasons.append(f"kind changed: {b.kind} -> {a.kind}")
        if b.kind == "def" or a.kind == "def":
            if b.exported_kind != a.exported_kind:
                reasons.append(
                    f"export visibility changed: {b.exported_kind} -> {a.exported_kind}"
                )
            if b.reducibility != a.reducibility:
                reasons.append(
                    f"reducibility changed: {b.reducibility or 'none'} -> "
                    f"{a.reducibility or 'none'}"
                )
            if (
                not ignore_exposed_bodies
                and b.exposed_body_hash
                and a.exposed_body_hash
                and b.exposed_body_hash != a.exposed_body_hash
            ):
                reasons.append("exposed definition body changed (outside proofs)")
        if b.level_count != a.level_count:
            reasons.append(
                f"universe parameter count changed: {b.level_count} -> {a.level_count}"
            )
        if b.kernel_type != a.kernel_type:
            reasons.append("kernel type changed")
        if reasons:
            modified.append(
                ModifiedDecl(
                    module=b.module,
                    name=b.name,
                    reasons=tuple(reasons),
                    before=b,
                    after=a,
                )
            )
        else:
            unchanged_count += 1

        added_std = sorted(
            ax for ax in set(a.axioms) - set(b.axioms) if ax in STANDARD_AXIOMS
        )
        if added_std:
            axiom_expansions.append(
                AxiomExpansion(
                    module=a.module,
                    name=a.name,
                    before_axioms=b.axioms,
                    after_axioms=a.axioms,
                    added_axioms=tuple(added_std),
                )
            )

    for key in sorted(after_map):
        a = after_map[key]
        bad = tuple(sorted(ax for ax in a.axioms if ax not in STANDARD_AXIOMS))
        if bad:
            non_standard_axioms.append(
                AxiomIssue(
                    module=a.module,
                    name=a.name,
                    non_standard=bad,
                    all_axioms=a.axioms,
                )
            )
        if key not in before_map:
            if allow_added_public or (allow_added_lemmas and a.kind == "thm"):
                added_allowed.append(a)
            else:
                disallowed_added.append(a)

    mode = (
        "allow-added-public"
        if allow_added_public
        else ("allow-added-lemmas" if allow_added_lemmas else "strict")
    )
    certified = not (
        removed
        or modified
        or disallowed_added
        or non_standard_axioms
        or (strict_axioms and axiom_expansions)
    )
    return ComparisonReport(
        certified=certified,
        mode=mode,
        modules=all_modules,
        unchanged_count=unchanged_count,
        before_count=len(before_map),
        after_count=len(after_map),
        removed=tuple(removed),
        modified=tuple(modified),
        added_allowed=tuple(added_allowed),
        disallowed_added=tuple(disallowed_added),
        non_standard_axioms=tuple(non_standard_axioms),
        axiom_expansions=tuple(axiom_expansions),
        strict_axioms=strict_axioms,
        ignore_exposed_bodies=ignore_exposed_bodies,
    )


def _escape_cell(text: str, max_len: int = 120) -> str:
    compact = " ".join(text.split())
    if len(compact) > max_len:
        compact = compact[: max_len - 1] + "…"
    return compact.replace("|", "\\|").replace("`", "\\`")


def render_markdown(report: ComparisonReport) -> str:
    """Format a comparison verdict as crisp Markdown suitable for PR descriptions or reviews."""
    status = "PASS" if report.certified else "FAIL"
    lines: list[str] = [
        f"### Signature-Preserving Refactor Check: **{status}**",
        "",
        f"- **Mode:** `{report.mode}`"
        + (" (`--strict-axioms`)" if report.strict_axioms else "")
        + (" (`--ignore-exposed-bodies`)" if report.ignore_exposed_bodies else ""),
        f"- **Modules checked:** {len(report.modules)}"
        + (
            " (" + ", ".join(f"`{m}`" for m in report.modules[:8])
            + (f", … +{len(report.modules) - 8} more" if len(report.modules) > 8 else "")
            + ")"
            if report.modules
            else ""
        ),
        f"- **Public declarations:** {report.unchanged_count}/{report.before_count} existing "
        f"unchanged, {len(report.modified)} modified, {len(report.removed)} removed, "
        f"{len(report.added_allowed)} added (allowed), "
        f"{len(report.disallowed_added)} added (disallowed)",
        f"- **Axioms:** "
        + (
            "standard-only (`propext`, `Classical.choice`, `Quot.sound`)"
            if not report.non_standard_axioms
            else f"{len(report.non_standard_axioms)} declaration(s) with non-standard axioms"
        ),
    ]

    if report.removed:
        lines.extend(["", "#### Removed public declarations", ""])
        for decl in report.removed:
            lines.append(
                f"- `{decl.name}` (`{decl.kind}` in `{decl.module}`): `{_escape_cell(decl.type_pp)}`"
            )

    if report.modified:
        lines.extend(["", "#### Modified public declarations", ""])
        for mod in report.modified:
            reasons = "; ".join(mod.reasons)
            lines.append(f"- `{mod.name}` (`{mod.module}`) — {reasons}")
            if mod.before.type_pp != mod.after.type_pp:
                lines.append(f"  - before: `{_escape_cell(mod.before.type_pp, 160)}`")
                lines.append(f"  - after:  `{_escape_cell(mod.after.type_pp, 160)}`")
            elif mod.before.kernel_type != mod.after.kernel_type:
                lines.append(
                    f"  - kernel before: `{_escape_cell(mod.before.kernel_type, 160)}`"
                )
                lines.append(
                    f"  - kernel after:  `{_escape_cell(mod.after.kernel_type, 160)}`"
                )

    if report.disallowed_added:
        lines.extend(["", "#### Disallowed added public declarations", ""])
        for decl in report.disallowed_added:
            lines.append(
                f"- `{decl.name}` (`{decl.kind}` in `{decl.module}`): `{_escape_cell(decl.type_pp)}`"
            )

    if report.non_standard_axioms:
        lines.extend(["", "#### Non-standard axioms", ""])
        for issue in report.non_standard_axioms:
            bad = ", ".join(f"`{ax}`" for ax in issue.non_standard)
            lines.append(f"- `{issue.name}` (`{issue.module}`): {bad}")

    if report.added_allowed:
        lines.extend(
            [
                "",
                "#### Added public API declarations (allowed)",
                "",
                "| Module | Declaration | Kind | Type | Axioms |",
                "|---|---|---|---|---|",
            ]
        )
        for decl in report.added_allowed:
            axs = ", ".join(decl.axioms) if decl.axioms else "(none)"
            lines.append(
                f"| `{decl.module}` | `{decl.name}` | `{decl.kind}` | "
                f"`{_escape_cell(decl.type_pp, 90)}` | `{axs}` |"
            )

    if report.axiom_expansions:
        label = "#### Standard axiom expansions (strict failure)" if report.strict_axioms else (
            "#### Standard axiom expansions (informational)"
        )
        lines.extend(["", label, ""])
        for exp in report.axiom_expansions:
            added = ", ".join(f"`{ax}`" for ax in exp.added_axioms)
            lines.append(f"- `{exp.name}` (`{exp.module}`): added {added}")

    return "\n".join(lines) + "\n"


def parse_snapshot_jsonl(output: str) -> tuple[Snapshot, list[str]]:
    """Parse JSONL emitted by `scripts/SigSnapshot.lean` into `(Snapshot, missing_modules)`."""
    decls: list[DeclSig] = []
    modules: list[str] = []
    missing: list[str] = []
    saw_summary = False
    for lineno, raw in enumerate(output.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        try:
            row = json.loads(line)
        except json.JSONDecodeError as exc:
            raise CertifierError(
                f"invalid JSON from SigSnapshot.lean at line {lineno}: {exc}"
            ) from exc
        if not isinstance(row, dict):
            raise CertifierError(f"expected JSON object at line {lineno}")
        if row.get("summary") is True:
            saw_summary = True
            modules = [str(m) for m in row.get("modules", [])]
            missing = [str(m) for m in row.get("missing", [])]
        else:
            decls.append(DeclSig.from_dict(row))
    if not saw_summary:
        raise CertifierError("SigSnapshot.lean output ended without a summary record")
    decls.sort(key=lambda d: (d.module, d.name))
    return Snapshot(modules=tuple(sorted(set(modules))), declarations=tuple(decls)), missing


def extract_snapshot(
    root: Path,
    lib_dir: Path,
    modules: list[str],
    *,
    use_lake: bool = True,
    tool: Path = TOOL,
    extra_lean_path: list[Path] | None = None,
) -> Snapshot:
    """Invoke `SigSnapshot.lean` on `modules` under `lib_dir` and return a `Snapshot`."""
    clean_modules = sorted({m.strip() for m in modules if m.strip()})
    if not clean_modules:
        return Snapshot(modules=(), declarations=())
    if not lib_dir.is_dir():
        raise CertifierError(f"build library directory does not exist: {lib_dir}")
    cmd = (
        ["lake", "env", "lean", "--run", str(tool), str(lib_dir)]
        if use_lake
        else ["lean", "--run", str(tool), str(lib_dir)]
    )
    env = os.environ.copy()
    if extra_lean_path:
        parts = [str(p) for p in extra_lean_path]
        if env.get("LEAN_PATH"):
            parts.append(env["LEAN_PATH"])
        env["LEAN_PATH"] = os.pathsep.join(parts)
    proc = subprocess.run(
        cmd,
        cwd=root,
        env=env,
        input="\n".join(clean_modules) + "\n",
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise CertifierError(f"SigSnapshot.lean failed (exit {proc.returncode}):\n{detail}")
    snapshot, missing = parse_snapshot_jsonl(proc.stdout)
    if missing:
        sample = ", ".join(missing[:5])
        suffix = f" (+{len(missing) - 5} more)" if len(missing) > 5 else ""
        raise CertifierError(
            f"missing compiled `.olean` outputs under {lib_dir} for {len(missing)} module(s): "
            f"{sample}{suffix}; build them first (e.g. `lake build {' '.join(missing[:5])}`)"
        )
    return snapshot


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        text=True,
    )


def resolve_merge_base(root: Path, base_ref: str, head_ref: str = "HEAD") -> str:
    """Resolve `merge-base(base_ref, head_ref)`, falling back to `base_ref` in shallow clones."""
    resolved = _git(root, "rev-parse", "--verify", "--end-of-options", f"{base_ref}^{{commit}}")
    if resolved.returncode != 0:
        raise CertifierError(
            f"cannot resolve base ref {base_ref!r}: {resolved.stderr.strip()}"
        )
    base_sha = resolved.stdout.strip()
    head_resolved = _git(
        root, "rev-parse", "--verify", "--end-of-options", f"{head_ref}^{{commit}}"
    )
    if head_resolved.returncode != 0:
        raise CertifierError(
            f"cannot resolve head ref {head_ref!r}: {head_resolved.stderr.strip()}"
        )
    mb = _git(root, "merge-base", base_sha, head_resolved.stdout.strip())
    return mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base_sha


def path_to_module(rel_path: str) -> str:
    """Convert `CslibFrontier/Foo/Bar.lean` into `CslibFrontier.Foo.Bar`."""
    p = Path(rel_path)
    if p.suffix != ".lean":
        raise CertifierError(f"expected `.lean` path, got {rel_path!r}")
    return ".".join(p.with_suffix("").parts)


def changed_library_modules(
    root: Path,
    base_ref: str,
    *,
    head_ref: str | None = None,
) -> tuple[str, list[str], list[str]]:
    """Return `(base_sha, before_modules, after_modules)` for `CslibFrontier/**/*.lean` changes."""
    target_head = head_ref or "HEAD"
    base_sha = resolve_merge_base(root, base_ref, target_head)
    diff_args = ["diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base_sha]
    if head_ref is not None:
        diff_args.append(head_ref)
    diff_args.extend(["--", "CslibFrontier/"])
    diff = _git(root, *diff_args)
    if diff.returncode != 0:
        raise CertifierError(f"git diff failed: {diff.stderr.strip()}")
    fields = diff.stdout.split("\0")
    before_mods: set[str] = set()
    after_mods: set[str] = set()
    for status, rel in zip(fields[0::2], fields[1::2]):
        if not rel.startswith("CslibFrontier/") or not rel.endswith(".lean"):
            continue
        mod = path_to_module(rel)
        if status == "A":
            after_mods.add(mod)
        elif status == "D":
            before_mods.add(mod)
        elif status in ("M", "T"):
            before_mods.add(mod)
            after_mods.add(mod)
    if head_ref is None:
        untracked = _git(
            root, "ls-files", "--others", "--exclude-standard", "-z", "--", "CslibFrontier/"
        )
        if untracked.returncode == 0:
            for rel in untracked.stdout.split("\0"):
                if rel.startswith("CslibFrontier/") and rel.endswith(".lean"):
                    after_mods.add(path_to_module(rel))
    return base_sha, sorted(before_mods), sorted(after_mods)


def _link_lake_packages(src_root: Path, dst_root: Path) -> None:
    """Share `.lake/packages` into a temporary base worktree without mutating `src_root`."""
    src_pkgs = src_root / ".lake" / "packages"
    if not src_pkgs.is_dir():
        return
    dst_lake = dst_root / ".lake"
    dst_lake.mkdir(parents=True, exist_ok=True)
    dst_pkgs = dst_lake / "packages"
    if not dst_pkgs.exists():
        os.symlink(src_pkgs.resolve(), dst_pkgs)
    src_cfg = src_root / ".lake" / "config"
    if src_cfg.is_dir() and not (dst_lake / "config").exists():
        shutil.copytree(src_cfg, dst_lake / "config")


def _lake_build(workdir: Path, modules: list[str]) -> None:
    if not modules:
        return
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "4")
    proc = subprocess.run(
        ["lake", "build", *modules],
        cwd=workdir,
        env=env,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise CertifierError(
            f"`lake build {' '.join(modules)}` failed in {workdir}:\n{detail}"
        )


def snapshot_from_base_worktree(
    root: Path,
    base_sha: str,
    modules: list[str],
    *,
    packages_root: Path | None = None,
    use_lake: bool = True,
) -> Snapshot:
    """Materialize `base_sha` in a temporary detached worktree, build `modules`, and snapshot."""
    if not modules:
        return Snapshot(modules=(), declarations=())
    with tempfile.TemporaryDirectory(prefix="sig-unchanged-base-") as tmp:
        wt_dir = Path(tmp) / "base"
        add = _git(root, "worktree", "add", "--detach", str(wt_dir), base_sha)
        if add.returncode != 0:
            raise CertifierError(
                f"failed to create temporary base worktree at {base_sha}: {add.stderr.strip()}"
            )
        try:
            _link_lake_packages(packages_root or root, wt_dir)
            _lake_build(wt_dir, modules)
            return extract_snapshot(
                wt_dir,
                wt_dir / ".lake" / "build" / "lib" / "lean",
                modules,
                use_lake=use_lake,
            )
        finally:
            _git(root, "worktree", "remove", "--force", str(wt_dir))


def load_snapshot_file(path: Path) -> Snapshot:
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise CertifierError(f"failed to read snapshot {path}: {exc}") from exc
    return Snapshot.from_dict(payload)


def save_snapshot_file(path: Path, snapshot: Snapshot) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(snapshot.to_dict(), indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Certify that existing public Lean declarations in modified CslibFrontier/ modules "
            "retain identical kernel types and standard-only axioms."
        )
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="repository root checkout (default: checkout containing this script)",
    )
    parser.add_argument(
        "--base",
        default="origin/main",
        help="git base ref used to discover modified CslibFrontier/ modules (default: origin/main)",
    )
    parser.add_argument(
        "--head",
        default=None,
        help="optional git head ref instead of working tree when discovering modified modules",
    )
    parser.add_argument(
        "--modules",
        nargs="+",
        default=None,
        help="explicit Lean module names (or CslibFrontier/.../*.lean paths) to check",
    )
    parser.add_argument(
        "--snapshot-out",
        type=Path,
        default=None,
        help="capture a single JSON snapshot from --lib-dir and write it to this file",
    )
    parser.add_argument(
        "--lib-dir",
        type=Path,
        default=None,
        help="compiled `.olean` root for --snapshot-out (default: <root>/.lake/build/lib/lean)",
    )
    parser.add_argument(
        "--before-snapshot",
        type=Path,
        default=None,
        help="pre-captured JSON snapshot for the before-state",
    )
    parser.add_argument(
        "--after-snapshot",
        type=Path,
        default=None,
        help="pre-captured JSON snapshot for the after-state",
    )
    parser.add_argument(
        "--before-lib-dir",
        type=Path,
        default=None,
        help="compiled `.olean` root for the before-state",
    )
    parser.add_argument(
        "--after-lib-dir",
        type=Path,
        default=None,
        help="compiled `.olean` root for the after-state (default: <root>/.lake/build/lib/lean)",
    )
    parser.add_argument(
        "--build-after",
        action="store_true",
        help="run `lake build` on target after-modules before snapshotting",
    )
    parser.add_argument(
        "--packages-root",
        type=Path,
        default=None,
        help="checkout whose `.lake/packages` is shared when building a temporary base worktree",
    )
    parser.add_argument(
        "--no-lake",
        action="store_true",
        help="invoke `lean --run` directly instead of `lake env lean --run`",
    )
    parser.add_argument(
        "--allow-added-lemmas",
        action="store_true",
        help="allow added public theorems/lemmas (reported separately) while rejecting "
        "removed/modified signatures and added non-theorem declarations",
    )
    parser.add_argument(
        "--allow-added-public",
        action="store_true",
        help="allow any added public declaration with standard-only axioms (reported separately)",
    )
    parser.add_argument(
        "--strict-axioms",
        action="store_true",
        help="also fail if an existing declaration adds any new standard axiom",
    )
    parser.add_argument(
        "--ignore-exposed-bodies",
        action="store_true",
        help="do not fail when an exposed definition's body changes while its type stays identical",
    )
    fmt = parser.add_mutually_exclusive_group()
    fmt.add_argument("--markdown", action="store_true", help="emit Markdown report (default)")
    fmt.add_argument("--json", action="store_true", help="emit machine-readable JSON report")
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="write report to FILE in addition to stdout",
    )
    return parser


def _normalize_module_args(items: list[str]) -> list[str]:
    result: list[str] = []
    for item in items:
        s = item.strip()
        if not s:
            continue
        if s.endswith(".lean") or "/" in s:
            result.append(path_to_module(s))
        else:
            result.append(s)
    return sorted(set(result))


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    root = args.root.resolve()
    use_lake = not args.no_lake

    try:
        # Mode 1: capture a single JSON snapshot.
        if args.snapshot_out is not None:
            lib_dir = (
                args.lib_dir.resolve()
                if args.lib_dir is not None
                else root / ".lake" / "build" / "lib" / "lean"
            )
            if args.modules:
                mods = _normalize_module_args(args.modules)
            else:
                _, _, mods = changed_library_modules(root, args.base, head_ref=args.head)
            snap = extract_snapshot(root, lib_dir, mods, use_lake=use_lake)
            save_snapshot_file(args.snapshot_out, snap)
            summary = {
                "snapshot": str(args.snapshot_out),
                "modules": list(snap.modules),
                "declarations": len(snap.declarations),
            }
            print(json.dumps(summary))
            return 0

        # Mode 2: compare two snapshots or build dirs or base worktree.
        if args.before_snapshot is not None and args.after_snapshot is not None:
            before_snap = load_snapshot_file(args.before_snapshot)
            after_snap = load_snapshot_file(args.after_snapshot)
        else:
            if args.modules:
                before_mods = _normalize_module_args(args.modules)
                after_mods = list(before_mods)
                base_sha = None
            else:
                base_sha, before_mods, after_mods = changed_library_modules(
                    root, args.base, head_ref=args.head
                )

            if args.before_snapshot is not None:
                before_snap = load_snapshot_file(args.before_snapshot)
            elif args.before_lib_dir is not None:
                before_snap = extract_snapshot(
                    root, args.before_lib_dir.resolve(), before_mods, use_lake=use_lake
                )
            else:
                if base_sha is None:
                    base_sha = resolve_merge_base(root, args.base, args.head or "HEAD")
                before_snap = snapshot_from_base_worktree(
                    root,
                    base_sha,
                    before_mods,
                    packages_root=args.packages_root.resolve() if args.packages_root else None,
                    use_lake=use_lake,
                )

            if args.after_snapshot is not None:
                after_snap = load_snapshot_file(args.after_snapshot)
            else:
                after_lib_dir = (
                    args.after_lib_dir.resolve()
                    if args.after_lib_dir is not None
                    else root / ".lake" / "build" / "lib" / "lean"
                )
                if args.build_after and after_mods:
                    _lake_build(root, after_mods)
                after_snap = extract_snapshot(
                    root, after_lib_dir, after_mods, use_lake=use_lake
                )

        report = compare_snapshots(
            before_snap,
            after_snap,
            allow_added_lemmas=args.allow_added_lemmas,
            allow_added_public=args.allow_added_public,
            strict_axioms=args.strict_axioms,
            ignore_exposed_bodies=args.ignore_exposed_bodies,
        )
        rendered = (
            json.dumps(report.to_dict(), indent=2, sort_keys=True) + "\n"
            if args.json
            else render_markdown(report)
        )
        if args.output is not None:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(rendered, encoding="utf-8")
        sys.stdout.write(rendered)
        return 0 if report.certified else 1
    except CertifierError as exc:
        print(f"check_sig_unchanged: error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
