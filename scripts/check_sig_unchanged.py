#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Compiled-signature refactor certifier for `CslibFrontier/` modules.

Usage:
  # Compare two built `.olean` directories (e.g. base worktree vs PR worktree):
  python3 scripts/check_sig_unchanged.py --before-lib-dir BASE_LIB --after-lib-dir HEAD_LIB \\
      [--base origin/main | --modules Mod1 Mod2 ...] [--allow-added-lemmas] [--json]

  # Compare two saved JSON snapshots (pure Python, no Lean invocation):
  python3 scripts/check_sig_unchanged.py --before-snapshot before.json \\
      --after-snapshot after.json [--allow-added-lemmas] [--json]

  # Capture a snapshot of built modules to JSON:
  python3 scripts/check_sig_unchanged.py --snapshot-out snap.json [--lib-dir DIR] \\
      [--base origin/main | --modules Mod1 Mod2 ...]

  # Automatically compare modified `CslibFrontier/` modules against `--base` (building the base
  # modules in an isolated temporary detached worktree):
  python3 scripts/check_sig_unchanged.py --base origin/main [--build-after] \\
      [--allow-added-lemmas]

Extracts every public declaration (`name`, `kind`, `exportedKind`, `safety`, `isNoncomputable`,
`isMeta`, `irPhase`, `reducibility`, `isProtected`, `isClass`, `implementedBy`, `extern`,
`instanceAttrs`, `levelParams`, `levelCount`, pretty `type`, canonical `kernelType` including
transitive same-module hidden auxiliaries, SHA-256 proof-erased `exposedBodyHash` including
transitive same-module hidden auxiliaries, and transitive `axioms`), plus module `export` aliases
and non-standard axiom audits across remaining exported non-private constants, from compiled
`.olean` artifacts via `scripts/SigSnapshot.lean`.

Certification passes (exit 0) iff:
1. Zero existing public declarations or `export` aliases were removed.
2. Every existing public declaration preserves its `kind`, `exportedKind`, `safety`,
   `isNoncomputable`, `isMeta`, `irPhase`, `isProtected`, `isClass`, `implementedBy`, `extern`,
   `instanceAttrs`, `levelCount`, canonical `kernelType` (with `Expr.mdata` and binder display
   names stripped, positional universe parameters instantiated before `Level.normalize`,
   `BinderInfo` and fully-qualified constants preserved, and transitive same-module hidden
   auxiliaries summarized), and for `def` declarations its `reducibility` and (when exported as
   `def` and not `--ignore-exposed-bodies`) SHA-256 proof-erased `exposedBodyHash`.
3. Every public declaration and every remaining exported non-private constant in the after-snapshot
   depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and
   with `--strict-axioms` no existing public declaration adds even a new standard axiom.
4. No new public declarations or `export` aliases were added (unless `--allow-added-lemmas`, which
   permits added standard-axiom public `thm` declarations and lists them separately, or
   `--allow-added-public`, which permits any added standard-axiom public declaration or `export`
   alias and lists them separately).

Added `private` helpers, proof-body rewrites, and `import` privatization are permitted when all
checked public surfaces and axioms remain certified.

Intentionally unchecked surfaces (not certified by this tool):
- Unexposed `public def` bodies (outside `@[expose]`, stored in `.olean.private`; they affect
  runtime / `import all` / intra-module unfolding rather than ordinary `import` definitional
  equality; their type, safety, computability, phase, reducibility, metadata, and axioms are
  checked).
- Binder display names (used by named-argument `(x := ...)` callers; erased for alpha-equivalence).
- Automation/tactic attributes beyond `instance` and `class` (e.g. `@[simp]`, `@[grind]`,
  `@[fun_prop]`, `@[ext]`, `@[aesop]`, custom notations/macros).
- Unused `private` declarations (e.g. an unreferenced `private` `sorry` not reachable from any
  exported non-private constant).
- Trust model: inspects compiled `.olean` artifacts and Lean's `exportedAxiomsExt` rather than
  running an independent external kernel checker; `SigSnapshot.lean` runs with
  `enableInitializersExecution` and `loadExts := true`, so inspect only trusted or sandboxed
  `.olean` outputs.

Exit codes: 0 when certified, 1 when certification fails, 2 on usage/git/build/environment errors.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
TOOL = Path(__file__).resolve().with_name("SigSnapshot.lean")
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
SCHEMA_VERSION = 1
PIN_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean")
MODULE_SEG_RE = re.compile(r"^[A-Za-z_À-ɏ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪÀ-ɏ]*$")
UNCHECKED_SURFACES = (
    "unexposed `public def` bodies (runtime/`import all`), binder display names `(x := ...)`, "
    "automation attributes beyond `instance`/`class` (`@[simp]`/`@[grind]`/`@[fun_prop]`), "
    "unused `private` `sorry`s, and trust in compiled `.olean`/`exportedAxiomsExt` artifacts"
)


class CertifierError(Exception):
    """Operational error (bad arguments, git failure, stale/missing `.olean`, or Lean failure)."""


def _require_str(row: dict[str, Any], field: str, *, default: str | None = None) -> str:
    if field not in row:
        if default is not None:
            return default
        raise CertifierError(f"snapshot object missing required string field {field!r}")
    val = row[field]
    if not isinstance(val, str):
        raise CertifierError(f"snapshot field {field!r} must be a string, got {type(val).__name__}")
    return val


def _require_bool(row: dict[str, Any], field: str, *, default: bool | None = None) -> bool:
    if field not in row:
        if default is not None:
            return default
        raise CertifierError(f"snapshot object missing required boolean field {field!r}")
    val = row[field]
    if not isinstance(val, bool):
        raise CertifierError(f"snapshot field {field!r} must be a bool, got {type(val).__name__}")
    return val


def _require_nonneg_int(row: dict[str, Any], field: str, *, default: int | None = None) -> int:
    if field not in row:
        if default is not None:
            return default
        raise CertifierError(f"snapshot object missing required integer field {field!r}")
    val = row[field]
    if type(val) is not int or val < 0:
        raise CertifierError(
            f"snapshot field {field!r} must be a non-negative integer, got {val!r}"
        )
    return val


def _require_str_list(
    row: dict[str, Any], field: str, *, default: list[str] | None = None
) -> list[str]:
    if field not in row:
        if default is not None:
            return list(default)
        raise CertifierError(f"snapshot object missing required list field {field!r}")
    val = row[field]
    if not isinstance(val, list) or not all(isinstance(x, str) for x in val):
        raise CertifierError(f"snapshot field {field!r} must be a list of strings")
    return list(val)


def validate_module_name(mod: str) -> str:
    """Validate a dotted Lean module name, rejecting path traversal and option-like prefixes."""
    s = mod.strip()
    if (
        not s
        or s.startswith("-")
        or s.startswith(".")
        or s.endswith(".")
        or "/" in s
        or "\\" in s
        or "\x00" in s
    ):
        raise CertifierError(f"invalid Lean module name: {mod!r}")
    segs = s.split(".")
    if not segs or any(not MODULE_SEG_RE.fullmatch(seg) for seg in segs):
        raise CertifierError(f"invalid Lean module name: {mod!r}")
    return s


@dataclass(frozen=True)
class ExportAlias:
    """An exported `export` alias recorded in a module's `aliasExtension`."""

    module: str
    alias: str
    target: str

    def to_dict(self) -> dict[str, str]:
        return {"module": self.module, "alias": self.alias, "target": self.target}

    @classmethod
    def from_dict(cls, row: Any) -> ExportAlias:
        if not isinstance(row, dict):
            raise CertifierError("snapshot export entry must be a JSON object")
        return cls(
            module=validate_module_name(_require_str(row, "module")),
            alias=_require_str(row, "alias"),
            target=_require_str(row, "target"),
        )


@dataclass(frozen=True)
class DeclSig:
    """Compiled-artifact public signature and metadata record for a single declaration."""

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
    safety: str = "safe"
    is_noncomputable: bool = False
    is_meta: bool = False
    ir_phase: str = "all"
    is_protected: bool = False
    is_class: bool = False
    implemented_by: str = ""
    extern: str = ""
    instance_attrs: tuple[str, ...] = ()

    @property
    def key(self) -> tuple[str, str]:
        return (self.module, self.name)

    def to_dict(self) -> dict[str, Any]:
        return {
            "module": self.module,
            "name": self.name,
            "kind": self.kind,
            "exportedKind": self.exported_kind,
            "safety": self.safety,
            "isNoncomputable": self.is_noncomputable,
            "isMeta": self.is_meta,
            "irPhase": self.ir_phase,
            "reducibility": self.reducibility,
            "isProtected": self.is_protected,
            "isClass": self.is_class,
            "implementedBy": self.implemented_by,
            "extern": self.extern,
            "instanceAttrs": list(self.instance_attrs),
            "levelParams": list(self.level_params),
            "levelCount": self.level_count,
            "type": self.type_pp,
            "kernelType": self.kernel_type,
            "exposedBodyHash": self.exposed_body_hash,
            "axioms": list(self.axioms),
        }

    @classmethod
    def from_dict(cls, row: Any) -> DeclSig:
        if not isinstance(row, dict):
            raise CertifierError("snapshot declaration entry must be a JSON object")
        module = validate_module_name(_require_str(row, "module"))
        name = _require_str(row, "name")
        kind = _require_str(row, "kind")
        exported_kind = _require_str(row, "exportedKind", default=kind)
        kernel_type = _require_str(row, "kernelType")
        level_params = tuple(_require_str_list(row, "levelParams", default=[]))
        level_count = _require_nonneg_int(row, "levelCount", default=len(level_params))
        axioms = tuple(sorted(_require_str_list(row, "axioms")))
        instance_attrs = tuple(sorted(_require_str_list(row, "instanceAttrs", default=[])))
        return cls(
            module=module,
            name=name,
            kind=kind,
            exported_kind=exported_kind,
            safety=_require_str(row, "safety", default="safe"),
            is_noncomputable=_require_bool(row, "isNoncomputable", default=False),
            is_meta=_require_bool(row, "isMeta", default=False),
            ir_phase=_require_str(row, "irPhase", default="all"),
            reducibility=_require_str(row, "reducibility", default=""),
            is_protected=_require_bool(row, "isProtected", default=False),
            is_class=_require_bool(row, "isClass", default=False),
            implemented_by=_require_str(row, "implementedBy", default=""),
            extern=_require_str(row, "extern", default=""),
            instance_attrs=instance_attrs,
            level_params=level_params,
            level_count=level_count,
            type_pp=_require_str(row, "type", default=kernel_type),
            kernel_type=kernel_type,
            exposed_body_hash=_require_str(row, "exposedBodyHash", default=""),
            axioms=axioms,
        )


@dataclass(frozen=True)
class AxiomIssue:
    """Non-standard axiom dependency found on an exported declaration."""

    module: str
    name: str
    non_standard: tuple[str, ...]
    all_axioms: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, row: Any) -> AxiomIssue:
        if not isinstance(row, dict):
            raise CertifierError("snapshot axiom issue entry must be a JSON object")
        module = validate_module_name(_require_str(row, "module"))
        name = _require_str(row, "name")
        all_ax = tuple(sorted(_require_str_list(row, "all_axioms")))
        non_std = tuple(sorted(_require_str_list(row, "non_standard")))
        return cls(module=module, name=name, non_standard=non_std, all_axioms=all_ax)


@dataclass(frozen=True)
class Snapshot:
    """Complete public declaration, export, and extra-axiom snapshot for a set of Lean modules."""

    modules: tuple[str, ...]
    declarations: tuple[DeclSig, ...]
    exports: tuple[ExportAlias, ...] = ()
    extra_exported_axioms: tuple[AxiomIssue, ...] = ()

    def by_key(self) -> dict[tuple[str, str], DeclSig]:
        result: dict[tuple[str, str], DeclSig] = {}
        for decl in self.declarations:
            if decl.key in result:
                raise CertifierError(f"duplicate declaration key {decl.key!r} in snapshot")
            result[decl.key] = decl
        return result

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": SCHEMA_VERSION,
            "modules": list(self.modules),
            "declarations": [d.to_dict() for d in self.declarations],
            "exports": [e.to_dict() for e in self.exports],
            "extra_exported_axioms": [a.to_dict() for a in self.extra_exported_axioms],
        }

    @classmethod
    def from_dict(cls, payload: Any) -> Snapshot:
        if not isinstance(payload, dict):
            raise CertifierError("snapshot JSON must be an object")
        version = payload.get("schema_version")
        if type(version) is not int or version != SCHEMA_VERSION:
            raise CertifierError(
                f"unsupported or missing snapshot schema_version {version!r} "
                f"(expected {SCHEMA_VERSION})"
            )
        raw_decls = payload.get("declarations")
        if not isinstance(raw_decls, list):
            raise CertifierError("snapshot JSON missing 'declarations' list")
        decls = tuple(DeclSig.from_dict(item) for item in raw_decls)
        seen_keys: set[tuple[str, str]] = set()
        for d in decls:
            if d.key in seen_keys:
                raise CertifierError(f"duplicate declaration key {d.key!r} in snapshot")
            seen_keys.add(d.key)
        raw_mods = payload.get("modules")
        if raw_mods is not None:
            if not isinstance(raw_mods, list) or not all(isinstance(m, str) for m in raw_mods):
                raise CertifierError("snapshot JSON 'modules' must be a list of strings")
            mods = tuple(sorted({validate_module_name(m) for m in raw_mods}))
        else:
            mods = tuple(sorted({d.module for d in decls}))
        raw_exports = payload.get("exports", [])
        if not isinstance(raw_exports, list):
            raise CertifierError("snapshot JSON 'exports' must be a list")
        exports = tuple(
            sorted(
                {ExportAlias.from_dict(item) for item in raw_exports},
                key=lambda e: (e.module, e.alias, e.target),
            )
        )
        raw_extra = payload.get("extra_exported_axioms", [])
        if not isinstance(raw_extra, list):
            raise CertifierError("snapshot JSON 'extra_exported_axioms' must be a list")
        extra_ax = tuple(
            sorted(
                (AxiomIssue.from_dict(item) for item in raw_extra),
                key=lambda a: (a.module, a.name),
            )
        )
        return cls(
            modules=mods,
            declarations=decls,
            exports=exports,
            extra_exported_axioms=extra_ax,
        )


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
    removed_exports: tuple[ExportAlias, ...] = ()
    added_exports_allowed: tuple[ExportAlias, ...] = ()
    disallowed_added_exports: tuple[ExportAlias, ...] = ()
    build_check: str = "not applicable"

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": SCHEMA_VERSION,
            "certified": self.certified,
            "mode": self.mode,
            "modules": list(self.modules),
            "build_check": self.build_check,
            "strict_axioms": self.strict_axioms,
            "ignore_exposed_bodies": self.ignore_exposed_bodies,
            "unchecked_surfaces": UNCHECKED_SURFACES,
            "counts": {
                "before": self.before_count,
                "after": self.after_count,
                "unchanged": self.unchanged_count,
                "removed": len(self.removed),
                "modified": len(self.modified),
                "added_allowed": len(self.added_allowed),
                "disallowed_added": len(self.disallowed_added),
                "removed_exports": len(self.removed_exports),
                "added_exports_allowed": len(self.added_exports_allowed),
                "disallowed_added_exports": len(self.disallowed_added_exports),
                "non_standard_axioms": len(self.non_standard_axioms),
                "axiom_expansions": len(self.axiom_expansions),
            },
            "removed": [d.to_dict() for d in self.removed],
            "modified": [m.to_dict() for m in self.modified],
            "added_allowed": [d.to_dict() for d in self.added_allowed],
            "disallowed_added": [d.to_dict() for d in self.disallowed_added],
            "removed_exports": [e.to_dict() for e in self.removed_exports],
            "added_exports_allowed": [e.to_dict() for e in self.added_exports_allowed],
            "disallowed_added_exports": [e.to_dict() for e in self.disallowed_added_exports],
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
    build_check: str = "not applicable",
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
        if b.exported_kind != a.exported_kind:
            reasons.append(
                f"export visibility changed: {b.exported_kind} -> {a.exported_kind}"
            )
        if b.safety != a.safety:
            reasons.append(f"safety changed: {b.safety} -> {a.safety}")
        if b.is_noncomputable != a.is_noncomputable:
            reasons.append(
                f"computability changed: noncomputable={b.is_noncomputable} -> {a.is_noncomputable}"
            )
        if b.is_meta != a.is_meta:
            reasons.append(f"meta phase changed: isMeta={b.is_meta} -> {a.is_meta}")
        if b.ir_phase != a.ir_phase:
            reasons.append(f"IR phase changed: {b.ir_phase} -> {a.ir_phase}")
        if b.is_protected != a.is_protected:
            reasons.append(
                f"protected visibility changed: {b.is_protected} -> {a.is_protected}"
            )
        if b.is_class != a.is_class:
            reasons.append(f"class attribute changed: {b.is_class} -> {a.is_class}")
        if b.implemented_by != a.implemented_by:
            reasons.append(
                f"implemented_by changed: {b.implemented_by or 'none'} -> "
                f"{a.implemented_by or 'none'}"
            )
        if b.extern != a.extern:
            reasons.append(
                f"extern attribute changed: {b.extern or 'none'} -> {a.extern or 'none'}"
            )
        if b.instance_attrs != a.instance_attrs:
            b_inst = ", ".join(b.instance_attrs) or "none"
            a_inst = ", ".join(a.instance_attrs) or "none"
            reasons.append(f"instance registration changed: {b_inst} -> {a_inst}")
        if b.kind == "def" or a.kind == "def":
            if b.reducibility != a.reducibility:
                reasons.append(
                    f"reducibility changed: {b.reducibility or 'none'} -> "
                    f"{a.reducibility or 'none'}"
                )
        if (
            not ignore_exposed_bodies
            and b.kind == "def"
            and a.kind == "def"
            and b.exported_kind == "def"
            and a.exported_kind == "def"
        ):
            if not b.exposed_body_hash or not a.exposed_body_hash:
                raise CertifierError(
                    f"missing exposedBodyHash on exported definition {b.name!r} in {b.module!r}"
                )
            if b.exposed_body_hash != a.exposed_body_hash:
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

    seen_ax_keys: set[tuple[str, str]] = set()
    for key in sorted(after_map):
        a = after_map[key]
        bad = tuple(sorted(ax for ax in a.axioms if ax not in STANDARD_AXIOMS))
        if bad:
            seen_ax_keys.add(key)
            non_standard_axioms.append(
                AxiomIssue(
                    module=a.module,
                    name=a.name,
                    non_standard=bad,
                    all_axioms=a.axioms,
                )
            )
        if key not in before_map:
            if not bad and (allow_added_public or (allow_added_lemmas and a.kind == "thm")):
                added_allowed.append(a)
            else:
                disallowed_added.append(a)

    for extra in after.extra_exported_axioms:
        ekey = (extra.module, extra.name)
        if ekey in seen_ax_keys:
            continue
        bad = tuple(sorted(ax for ax in extra.all_axioms if ax not in STANDARD_AXIOMS))
        if bad:
            seen_ax_keys.add(ekey)
            non_standard_axioms.append(
                AxiomIssue(
                    module=extra.module,
                    name=extra.name,
                    non_standard=bad,
                    all_axioms=extra.all_axioms,
                )
            )

    before_exports = set(before.exports)
    after_exports = set(after.exports)
    removed_exports = tuple(
        sorted(before_exports - after_exports, key=lambda e: (e.module, e.alias, e.target))
    )
    new_exports = sorted(
        after_exports - before_exports, key=lambda e: (e.module, e.alias, e.target)
    )
    if allow_added_public:
        added_exports_allowed = tuple(new_exports)
        disallowed_added_exports: tuple[ExportAlias, ...] = ()
    else:
        added_exports_allowed = ()
        disallowed_added_exports = tuple(new_exports)

    mode = (
        "allow-added-public"
        if allow_added_public
        else ("allow-added-lemmas" if allow_added_lemmas else "strict")
    )
    certified = not (
        removed
        or modified
        or disallowed_added
        or removed_exports
        or disallowed_added_exports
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
        removed_exports=removed_exports,
        added_exports_allowed=added_exports_allowed,
        disallowed_added_exports=disallowed_added_exports,
        build_check=build_check,
    )


def _code_span(text: str, *, escape_pipe: bool = False) -> str:
    """Wrap `text` in a CommonMark code span using enough backticks to avoid escaping."""
    rendered = text.replace("|", "\\|") if escape_pipe else text
    runs = re.findall(r"`+", rendered)
    fence = "`" * (max((len(r) for r in runs), default=0) + 1)
    if rendered.startswith("`") or rendered.endswith("`") or (
        rendered.startswith(" ") and rendered.endswith(" ") and rendered.strip()
    ):
        return f"{fence} {rendered} {fence}"
    return f"{fence}{rendered}{fence}"


def _compact_text(text: str, max_len: int = 120) -> str:
    compact = " ".join(text.split())
    if len(compact) > max_len:
        return compact[: max_len - 1] + "…"
    return compact


def _diff_pair(before: str, after: str, max_len: int = 220) -> tuple[str, str]:
    """Return compact strings centered around the first differing position if over `max_len`."""
    b = " ".join(before.split())
    a = " ".join(after.split())
    if len(b) <= max_len and len(a) <= max_len:
        return b, a
    idx = 0
    limit = min(len(b), len(a))
    while idx < limit and b[idx] == a[idx]:
        idx += 1
    start = max(0, idx - 40)

    def _slice(s: str) -> str:
        prefix = "…" if start > 0 else ""
        avail = max_len - len(prefix)
        chunk = s[start:]
        if len(chunk) > avail:
            return prefix + chunk[: max(1, avail - 1)] + "…"
        return prefix + chunk

    return _slice(b), _slice(a)


def render_markdown(report: ComparisonReport) -> str:
    """Format a comparison verdict as crisp Markdown suitable for PR descriptions or reviews."""
    status = "PASS" if report.certified else "FAIL"
    lines: list[str] = [
        f"### Signature-Preserving Refactor Check: **{status}**",
        "",
        f"- **Mode:** `{report.mode}`"
        + (" (`--strict-axioms`)" if report.strict_axioms else "")
        + (" (`--ignore-exposed-bodies`)" if report.ignore_exposed_bodies else ""),
        f"- **Build freshness:** {report.build_check}",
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
        "- **Axioms:** "
        + (
            "standard-only (`propext`, `Classical.choice`, `Quot.sound`)"
            if not report.non_standard_axioms
            else f"{len(report.non_standard_axioms)} declaration(s) with non-standard axioms"
        ),
        f"- **Unchecked surfaces:** {UNCHECKED_SURFACES}.",
    ]

    if report.removed:
        lines.extend(["", "#### Removed public declarations", ""])
        for decl in report.removed:
            span = _code_span(_compact_text(decl.type_pp))
            lines.append(f"- `{decl.name}` (`{decl.kind}` in `{decl.module}`): {span}")

    if report.modified:
        lines.extend(["", "#### Modified public declarations", ""])
        for mod in report.modified:
            reasons = "; ".join(mod.reasons)
            lines.append(f"- `{mod.name}` (`{mod.module}`) — {reasons}")
            if mod.before.type_pp != mod.after.type_pp:
                b_pp, a_pp = _diff_pair(mod.before.type_pp, mod.after.type_pp)
                lines.append(f"  - before: {_code_span(b_pp)}")
                lines.append(f"  - after:  {_code_span(a_pp)}")
            if mod.before.kernel_type != mod.after.kernel_type:
                b_kt, a_kt = _diff_pair(mod.before.kernel_type, mod.after.kernel_type)
                lines.append(f"  - kernel before: {_code_span(b_kt)}")
                lines.append(f"  - kernel after:  {_code_span(a_kt)}")

    if report.disallowed_added:
        lines.extend(["", "#### Disallowed added public declarations", ""])
        for decl in report.disallowed_added:
            span = _code_span(_compact_text(decl.type_pp))
            lines.append(f"- `{decl.name}` (`{decl.kind}` in `{decl.module}`): {span}")

    if report.removed_exports:
        lines.extend(["", "#### Removed `export` aliases", ""])
        for exp in report.removed_exports:
            lines.append(f"- `{exp.alias}` -> `{exp.target}` (`{exp.module}`)")

    if report.disallowed_added_exports:
        lines.extend(["", "#### Disallowed added `export` aliases", ""])
        for exp in report.disallowed_added_exports:
            lines.append(f"- `{exp.alias}` -> `{exp.target}` (`{exp.module}`)")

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
            tcell = _code_span(_compact_text(decl.type_pp, 90), escape_pipe=True)
            lines.append(
                f"| `{decl.module}` | `{decl.name}` | `{decl.kind}` | {tcell} | `{axs}` |"
            )

    if report.added_exports_allowed:
        lines.extend(["", "#### Added `export` aliases (allowed)", ""])
        for exp in report.added_exports_allowed:
            lines.append(f"- `{exp.alias}` -> `{exp.target}` (`{exp.module}`)")

    if report.axiom_expansions:
        label = (
            "#### Standard axiom expansions (strict failure)"
            if report.strict_axioms
            else "#### Standard axiom expansions (informational)"
        )
        lines.extend(["", label, ""])
        for exp in report.axiom_expansions:
            added = ", ".join(f"`{ax}`" for ax in exp.added_axioms)
            lines.append(f"- `{exp.name}` (`{exp.module}`): added {added}")

    return "\n".join(lines) + "\n"


def parse_snapshot_jsonl(output: str) -> tuple[Snapshot, list[str]]:
    """Parse JSONL emitted by `scripts/SigSnapshot.lean` into `(Snapshot, missing_modules)`."""
    decls: list[DeclSig] = []
    exports: list[ExportAlias] = []
    extra_ax: list[AxiomIssue] = []
    modules: list[str] = []
    missing: list[str] = []
    saw_summary = False
    seen_keys: set[tuple[str, str]] = set()
    for lineno, raw in enumerate(output.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        if saw_summary:
            raise CertifierError(
                f"unexpected trailing record after summary at SigSnapshot.lean line {lineno}"
            )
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
            modules = [validate_module_name(m) for m in _require_str_list(row, "modules")]
            missing = [validate_module_name(m) for m in _require_str_list(row, "missing")]
            expected_decls = _require_nonneg_int(row, "declarations")
            if expected_decls != len(decls):
                raise CertifierError(
                    f"SigSnapshot.lean summary count mismatch: expected {expected_decls} "
                    f"declarations, got {len(decls)}"
                )
            if "exports" in row:
                expected_exp = _require_nonneg_int(row, "exports")
                if expected_exp != len(exports):
                    raise CertifierError(
                        f"SigSnapshot.lean summary count mismatch: expected {expected_exp} "
                        f"exports, got {len(exports)}"
                    )
            if "exportedAxiomIssues" in row:
                expected_ax = _require_nonneg_int(row, "exportedAxiomIssues")
                if expected_ax != len(extra_ax):
                    raise CertifierError(
                        f"SigSnapshot.lean summary count mismatch: expected {expected_ax} "
                        f"exportedAxiomIssues, got {len(extra_ax)}"
                    )
        elif row.get("export") is True:
            exports.append(ExportAlias.from_dict(row))
        elif row.get("exportedAxiomIssue") is True:
            mod = validate_module_name(_require_str(row, "module"))
            name = _require_str(row, "name")
            all_ax = tuple(sorted(_require_str_list(row, "axioms")))
            bad = tuple(sorted(ax for ax in all_ax if ax not in STANDARD_AXIOMS))
            extra_ax.append(
                AxiomIssue(module=mod, name=name, non_standard=bad, all_axioms=all_ax)
            )
        else:
            decl = DeclSig.from_dict(row)
            if decl.key in seen_keys:
                raise CertifierError(f"duplicate declaration key {decl.key!r} from SigSnapshot")
            seen_keys.add(decl.key)
            decls.append(decl)
    if not saw_summary:
        raise CertifierError("SigSnapshot.lean output ended without a summary record")
    decls.sort(key=lambda d: (d.module, d.name))
    sorted_exports = tuple(
        sorted(set(exports), key=lambda e: (e.module, e.alias, e.target))
    )
    sorted_extra = tuple(sorted(extra_ax, key=lambda a: (a.module, a.name)))
    return (
        Snapshot(
            modules=tuple(sorted(set(modules))),
            declarations=tuple(decls),
            exports=sorted_exports,
            extra_exported_axioms=sorted_extra,
        ),
        missing,
    )


def _run_subprocess(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    input_text: str | None = None,
) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            input=input_text,
            capture_output=True,
            text=True,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise CertifierError(f"failed to execute {cmd[0]!r}: {exc}") from exc


def _lake_project_root_for_lib(lib_dir: Path) -> Path | None:
    resolved = lib_dir.resolve()
    if len(resolved.parts) >= 4 and resolved.parts[-4:] == (".lake", "build", "lib", "lean"):
        cand = resolved.parents[3]
        if (cand / "lakefile.toml").is_file() or (cand / "lakefile.lean").is_file():
            return cand
    return None


def _module_trace_outputs_present(lib_dir: Path, module: str) -> bool:
    """Verify unpacked physical artifacts against Lake's `.trace` format when a trace exists."""
    base = lib_dir.joinpath(*module.split("."))
    trace_path = base.with_suffix(".trace")
    if not trace_path.is_file():
        return True
    ir_base = lib_dir.parent.parent / "ir" / Path(*module.split("."))
    try:
        outputs = json.loads(trace_path.read_text(encoding="utf-8"))["outputs"]
        if not isinstance(outputs, dict):
            return False
        parts = outputs["o"]
        if not isinstance(parts, list):
            return False
        is_module = outputs.get("m", len(parts) > 1)
        if not isinstance(is_module, bool) or len(parts) != (3 if is_module else 1):
            return False
        required: list[tuple[Path, str, Any]] = [
            (base, ext, desc)
            for ext, desc in zip(("olean", "olean.server", "olean.private"), parts)
        ]
        if "i" in outputs:
            required.append((base, "ilean", outputs["i"]))
        for key, ext in (("rs", "ir.sig"), ("r", "ir"), ("c", "c"), ("b", "bc"), ("l", "ltar")):
            if key in outputs:
                required.append((base if key in {"rs", "r"} else ir_base, ext, outputs[key]))
        return all(
            isinstance(desc, str)
            and re.fullmatch(r"[0-9a-fA-F]{16}\." + re.escape(ext), desc) is not None
            and Path(f"{path}.{ext}").is_file()
            for path, ext, desc in required
        )
    except (OSError, ValueError, KeyError, TypeError):
        return False


def check_build_freshness(
    root: Path,
    lib_dir: Path,
    modules: list[str],
    *,
    use_lake: bool = True,
    skip_check: bool = False,
) -> str:
    """Verify compiled `.olean` artifacts in `lib_dir` are present and current against sources."""
    clean_modules = sorted({validate_module_name(m) for m in modules if m.strip()})
    if skip_check:
        return "skipped (--no-build-check)"
    if not clean_modules:
        return "no modules to check"
    resolved_lib = lib_dir.resolve()
    if not resolved_lib.is_dir():
        raise CertifierError(f"build library directory does not exist: {lib_dir}")

    lake_root = _lake_project_root_for_lib(resolved_lib) if use_lake else None
    src_root = lake_root if lake_root is not None else resolved_lib
    stale: list[str] = []
    missing: list[str] = []
    for mod in clean_modules:
        rel = Path(*mod.split("."))
        olean = resolved_lib / rel.with_suffix(".olean")
        if not olean.is_file():
            missing.append(mod)
            continue
        server = Path(f"{olean}.server")
        private = Path(f"{olean}.private")
        if server.exists() != private.exists():
            raise CertifierError(f"incomplete split module outputs for {mod} under {resolved_lib}")
        required = [olean, server, private] if server.is_file() else [olean]
        src = src_root / rel.with_suffix(".lean")
        if src.is_file():
            src_mtime = src.stat().st_mtime_ns
            if any(p.stat().st_mtime_ns < src_mtime for p in required):
                stale.append(mod)
                continue
        if lake_root is not None and not _module_trace_outputs_present(resolved_lib, mod):
            stale.append(mod)
    if missing:
        sample = ", ".join(missing[:5])
        raise CertifierError(
            f"missing compiled `.olean` outputs under {resolved_lib} for {len(missing)} "
            f"module(s): {sample}; build them first (or pass `--build-after` / `--no-build-check`)"
        )
    if stale:
        sample = ", ".join(stale[:5])
        raise CertifierError(
            f"stale compiled `.olean` outputs under {resolved_lib} for {len(stale)} module(s): "
            f"{sample}; rebuild first (or pass `--build-after` / `--no-build-check`)"
        )
    if lake_root is not None:
        proc = _run_subprocess(["lake", "build", "--no-build", *clean_modules], cwd=lake_root)
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout).strip()
            raise CertifierError(
                f"build outputs in {resolved_lib} are missing or stale (`lake build --no-build` "
                f"failed); rebuild first (or pass `--build-after` / `--no-build-check`):\n{detail}"
            )
        return "checked current by `lake build --no-build`"
    return "checked source timestamps against `.olean` outputs"


def extract_snapshot(
    root: Path,
    lib_dir: Path,
    modules: list[str],
    *,
    use_lake: bool = True,
    tool: Path = TOOL,
    exclude_lib_dirs: list[Path] | None = None,
) -> Snapshot:
    """Invoke `SigSnapshot.lean` on `modules` under `lib_dir` and return a `Snapshot`."""
    clean_modules = sorted({validate_module_name(m) for m in modules if m.strip()})
    if not clean_modules:
        return Snapshot(modules=(), declarations=())
    resolved_lib = lib_dir.resolve()
    if not resolved_lib.is_dir():
        raise CertifierError(f"build library directory does not exist: {lib_dir}")

    excludes: list[Path] = []
    default_lib = (root.resolve() / ".lake" / "build" / "lib" / "lean").resolve()
    if default_lib != resolved_lib:
        excludes.append(default_lib)
    for ex in exclude_lib_dirs or ():
        ex_res = ex.resolve()
        if ex_res != resolved_lib and ex_res not in excludes:
            excludes.append(ex_res)

    exclude_args: list[str] = []
    for ex in excludes:
        exclude_args.extend(["--exclude-lib-dir", str(ex)])

    lake_root = _lake_project_root_for_lib(resolved_lib) if use_lake else None
    run_cwd = lake_root if lake_root is not None else root.resolve()
    cmd = (
        ["lake", "env", "lean", "--run", str(tool), *exclude_args, str(resolved_lib)]
        if use_lake
        else ["lean", "--run", str(tool), *exclude_args, str(resolved_lib)]
    )
    env = os.environ.copy()
    exclude_set = {str(p) for p in excludes}
    if env.get("LEAN_PATH"):
        kept = [
            entry
            for entry in env["LEAN_PATH"].split(os.pathsep)
            if entry and str(Path(entry).resolve()) not in exclude_set
        ]
        if kept:
            env["LEAN_PATH"] = os.pathsep.join(kept)
        else:
            env.pop("LEAN_PATH", None)

    proc = _run_subprocess(
        cmd,
        cwd=run_cwd,
        env=env,
        input_text="\n".join(clean_modules) + "\n",
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise CertifierError(f"SigSnapshot.lean failed (exit {proc.returncode}):\n{detail}")
    snapshot, missing = parse_snapshot_jsonl(proc.stdout)
    if missing:
        sample = ", ".join(missing[:5])
        suffix = f" (+{len(missing) - 5} more)" if len(missing) > 5 else ""
        raise CertifierError(
            f"missing compiled `.olean` outputs under {resolved_lib} for {len(missing)} "
            f"module(s): {sample}{suffix}; build them first "
            f"(e.g. `lake build {' '.join(missing[:5])}`)"
        )
    return snapshot


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return _run_subprocess(["git", "-C", str(root), *args])


def _resolve_commit(root: Path, ref: str, label: str) -> str:
    if not ref or not ref.strip():
        raise CertifierError(f"{label} ref must be non-empty")
    resolved = _git(root, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    if resolved.returncode != 0:
        raise CertifierError(f"cannot resolve {label} ref {ref!r}: {resolved.stderr.strip()}")
    return resolved.stdout.strip()


def resolve_merge_base(root: Path, base_ref: str, head_ref: str = "HEAD") -> str:
    """Resolve `merge-base(base_ref, head_ref)`, falling back to `base_ref` in shallow clones."""
    base_sha = _resolve_commit(root, base_ref, "base")
    head_sha = _resolve_commit(root, head_ref, "head")
    mb = _git(root, "merge-base", base_sha, head_sha)
    return mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base_sha


def path_to_module(rel_path: str) -> str:
    """Convert `CslibFrontier/Foo/Bar.lean` into `CslibFrontier.Foo.Bar`."""
    if not rel_path or "\\" in rel_path or "\x00" in rel_path:
        raise CertifierError(f"invalid relative `.lean` path: {rel_path!r}")
    p = Path(rel_path)
    if p.is_absolute() or p.suffix != ".lean":
        raise CertifierError(f"expected relative `.lean` path, got {rel_path!r}")
    parts = p.with_suffix("").parts
    if not parts or any(part in ("", ".", "..") for part in parts):
        raise CertifierError(f"invalid relative `.lean` path: {rel_path!r}")
    return validate_module_name(".".join(parts))


def changed_library_modules(
    root: Path,
    base_ref: str,
    *,
    head_ref: str | None = None,
) -> tuple[str, list[str], list[str]]:
    """Return `(base_sha, before_modules, after_modules)` for `CslibFrontier/**/*.lean` changes."""
    if head_ref is not None and not head_ref.strip():
        raise CertifierError("--head ref must be non-empty")
    target_head = head_ref if head_ref is not None else "HEAD"
    head_sha = _resolve_commit(root, target_head, "head")
    base_sha = resolve_merge_base(root, base_ref, head_sha)
    diff_args = ["diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base_sha]
    if head_ref is not None:
        diff_args.append(head_sha)
    diff_args.extend(["--", "CslibFrontier/"])
    diff = _git(root, *diff_args)
    if diff.returncode != 0:
        raise CertifierError(f"git diff failed: {diff.stderr.strip()}")
    fields = [f for f in diff.stdout.split("\0") if f != ""]
    if len(fields) % 2 != 0:
        raise CertifierError("unexpected malformed output from `git diff --name-status -z`")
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
        else:
            raise CertifierError(
                f"unexpected git diff status {status!r} for {rel!r} "
                "(resolve unmerged/conflict entries first)"
            )
    if head_ref is None:
        untracked = _git(
            root, "ls-files", "--others", "--exclude-standard", "-z", "--", "CslibFrontier/"
        )
        if untracked.returncode != 0:
            raise CertifierError(f"git ls-files failed: {untracked.stderr.strip()}")
        for rel in untracked.stdout.split("\0"):
            if rel.startswith("CslibFrontier/") and rel.endswith(".lean"):
                after_mods.add(path_to_module(rel))
    return base_sha, sorted(before_mods), sorted(after_mods)


def _same_pin_file(src: Path, dst: Path) -> bool:
    if src.is_file() and not src.is_symlink() and dst.is_file() and not dst.is_symlink():
        return src.read_bytes() == dst.read_bytes()
    return not (src.exists() or src.is_symlink() or dst.exists() or dst.is_symlink())


def _pinned_package_clean(pkg_dir: Path, expected_rev: str) -> bool:
    if pkg_dir.is_symlink() or not (pkg_dir / ".git").exists():
        return False
    head = _run_subprocess(["git", "--no-optional-locks", "-C", str(pkg_dir), "rev-parse", "HEAD"])
    if head.returncode != 0 or head.stdout.strip() != expected_rev:
        return False
    status = _run_subprocess(
        [
            "git",
            "--no-optional-locks",
            "-C",
            str(pkg_dir),
            "status",
            "--porcelain",
            "--untracked-files=normal",
            "--",
            ".",
            ":(exclude).lake",
        ]
    )
    return status.returncode == 0 and not status.stdout


def _verify_pin_parity(src_root: Path, dst_root: Path) -> list[str] | None:
    """Verify pin parity across toolchain/manifest/lakefiles; return manifest git package names."""
    mismatched = [
        name for name in PIN_FILES if not _same_pin_file(src_root / name, dst_root / name)
    ]
    if mismatched:
        raise CertifierError(
            "cannot seed temporary base worktree across mismatched pin/config file(s): "
            f"{', '.join(mismatched)}; build the base commit separately and pass "
            "`--before-lib-dir` or `--before-snapshot`"
        )
    manifest = dst_root / "lake-manifest.json"
    if not manifest.is_file():
        return None
    try:
        entries = json.loads(manifest.read_bytes())["packages"]
        if not isinstance(entries, list):
            raise ValueError("expected manifest packages list")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise CertifierError(f"cannot parse {manifest}: {exc}") from exc
    src_pkgs = src_root / ".lake" / "packages"
    if not src_pkgs.is_dir():
        return []
    names: list[str] = []
    seen: set[str] = set()
    for entry in entries:
        if not isinstance(entry, dict):
            raise CertifierError(f"invalid package entry in {manifest}")
        name = entry.get("name")
        if (
            not isinstance(name, str)
            or not name
            or name in {".", "..", "*"}
            or "/" in name
            or "\\" in name
            or name in seen
        ):
            raise CertifierError(f"invalid or duplicate manifest package name {name!r}")
        seen.add(name)
        if entry.get("type") != "git":
            continue
        rev = entry.get("rev")
        if not isinstance(rev, str) or not _pinned_package_clean(src_pkgs / name, rev):
            raise CertifierError(
                f"source package {name!r} under {src_pkgs} is missing, dirty, symlinked, or not "
                f"at pinned rev {rev!r}; build the base commit separately and pass "
                "`--before-lib-dir` or `--before-snapshot`"
            )
        names.append(name)
    return names


def _copy_tree_isolated(src: Path, dst: Path) -> None:
    """Copy a cache directory with independent files, dereferencing symlinks."""
    if dst.exists() or dst.is_symlink():
        raise CertifierError(f"refusing to overwrite existing destination path: {dst}")
    try:
        shutil.copytree(src, dst, symlinks=False)
    except OSError as exc:
        raise CertifierError(f"failed to copy isolated cache {src} -> {dst}: {exc}") from exc


def _isolate_git_dir(src_git: Path, dst_git: Path) -> None:
    """Materialize an independent `.git` directory so worktree Git ops never mutate `src_git`."""
    try:
        if src_git.is_file() or (src_git.is_symlink() and src_git.resolve().is_file()):
            raw = src_git.read_text(encoding="utf-8").strip()
            if not raw.startswith("gitdir:"):
                raise CertifierError(f"unsupported .git file format: {src_git}")
            gitdir = (src_git.parent / raw.split(":", 1)[1].strip()).resolve()
        else:
            gitdir = src_git.resolve()
        commondir = gitdir
        common_file = gitdir / "commondir"
        if common_file.is_file():
            commondir = (gitdir / common_file.read_text(encoding="utf-8").strip()).resolve()

        dst_git.mkdir(parents=True, exist_ok=True)
        head_src = gitdir / "HEAD"
        if head_src.is_file():
            shutil.copy2(head_src, dst_git / "HEAD")
        else:
            (dst_git / "HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
        for fname in ("config", "packed-refs", "shallow", "index"):
            cand = gitdir / fname if (gitdir / fname).is_file() else commondir / fname
            if cand.is_file():
                shutil.copy2(cand, dst_git / fname)
        if (dst_git / "config").is_file():
            _run_subprocess(
                ["git", "config", "--file", str(dst_git / "config"), "--unset-all", "core.worktree"]
            )
            _run_subprocess(
                ["git", "config", "--file", str(dst_git / "config"), "core.bare", "false"]
            )
        for dname in ("refs", "info", "reftable"):
            cand = gitdir / dname if (gitdir / dname).is_dir() else commondir / dname
            if cand.is_dir():
                shutil.copytree(cand, dst_git / dname, symlinks=False, dirs_exist_ok=True)
            elif dname != "reftable":
                (dst_git / dname).mkdir(parents=True, exist_ok=True)

        def _link_or_copy(s: str, d: str) -> None:
            try:
                os.link(s, d)
            except OSError:
                shutil.copy2(s, d)

        objects_src = commondir / "objects"
        if objects_src.is_dir():
            shutil.copytree(
                objects_src,
                dst_git / "objects",
                copy_function=_link_or_copy,
                symlinks=False,
                dirs_exist_ok=True,
            )
        else:
            (dst_git / "objects").mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        raise CertifierError(f"failed to isolate .git directory {src_git}: {exc}") from exc


def _seed_package_isolated(src_pkg: Path, dst_pkg: Path) -> None:
    """Seed one package directory without sharing mutable `.lake` or `.git` state."""
    if src_pkg.is_symlink():
        raise CertifierError(f"refusing to seed from symlinked package directory: {src_pkg}")
    src_real = src_pkg.resolve()
    dst_pkg.mkdir(parents=True, exist_ok=True)

    def _link_or_copy(s: str, d: str) -> None:
        try:
            os.link(s, d)
        except OSError:
            shutil.copy2(s, d)

    def _is_within(child: Path, parent: Path) -> bool:
        try:
            child.relative_to(parent)
            return True
        except ValueError:
            return False

    try:
        for entry in src_pkg.iterdir():
            name = entry.name
            target = dst_pkg / name
            if name == ".lake":
                _copy_tree_isolated(entry, target)
            elif name == ".git":
                _isolate_git_dir(entry, target)
            elif entry.is_symlink():
                link_target = os.readlink(entry)
                resolved = entry.resolve()
                if os.path.isabs(link_target) or not _is_within(resolved, src_real):
                    if resolved.is_dir():
                        shutil.copytree(resolved, target, symlinks=False)
                    elif resolved.exists():
                        shutil.copy2(resolved, target, follow_symlinks=True)
                else:
                    os.symlink(link_target, target)
            elif entry.is_dir():
                shutil.copytree(entry, target, copy_function=_link_or_copy, symlinks=True)
            else:
                _link_or_copy(str(entry), str(target))
        for dirpath, dirnames, filenames in os.walk(dst_pkg, followlinks=False):
            cur = Path(dirpath)
            if cur == dst_pkg:
                dirnames[:] = [d for d in dirnames if d not in (".lake", ".git")]
            for fname in list(dirnames) + list(filenames):
                child = cur / fname
                if not child.is_symlink():
                    continue
                link_target = os.readlink(child)
                rel = child.relative_to(dst_pkg)
                resolved = (src_real / rel).resolve()
                if os.path.isabs(link_target) or not _is_within(resolved, src_real):
                    child.unlink()
                    if resolved.is_dir():
                        shutil.copytree(resolved, child, symlinks=False)
                        if fname in dirnames:
                            dirnames.remove(fname)
                    elif resolved.exists():
                        shutil.copy2(resolved, child, follow_symlinks=True)
    except OSError as exc:
        raise CertifierError(f"failed to seed isolated package {src_pkg}: {exc}") from exc


def _git_primary_root(checkout: Path) -> Path | None:
    proc = _git(checkout, "rev-parse", "--path-format=absolute", "--git-common-dir")
    if proc.returncode != 0 or not proc.stdout.strip():
        return None
    return Path(proc.stdout.strip()).parent.resolve()


def _seed_isolated_lake_cache(src_root: Path, dst_root: Path) -> None:
    """Seed `.lake` into a temporary base worktree with pin verification and full isolation.

    Never symlinks `.lake/packages` or shares mutable `.lake`/`.git` files with `src_root`.
    Delegates to `scripts/worktree.sh seed` when seeding from the primary checkout; otherwise
    enforces the same pin-parity and isolated-inode copy contract directly.
    """
    src_root = src_root.resolve()
    dst_root = dst_root.resolve()
    manifest_pkgs = _verify_pin_parity(src_root, dst_root)
    src_lake = src_root / ".lake"
    src_pkgs = src_lake / "packages"
    if not src_pkgs.is_dir():
        return
    if src_lake.is_symlink() or src_pkgs.is_symlink():
        raise CertifierError(f"refusing to seed from symlinked `.lake/packages`: {src_pkgs}")

    worktree_sh = src_root / "scripts" / "worktree.sh"
    primary = _git_primary_root(src_root)
    if worktree_sh.is_file() and primary is not None and src_root == primary:
        env = {**os.environ, "COMPLEXITYLIB_WORKTREE_SKIP_CACHE_BOOTSTRAP": "1"}
        proc = _run_subprocess(
            ["bash", str(worktree_sh), "seed", str(dst_root)], cwd=src_root, env=env
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout).strip()
            raise CertifierError(f"`scripts/worktree.sh seed` failed:\n{detail}")
        dst_pkgs = dst_root / ".lake" / "packages"
        if dst_pkgs.is_symlink():
            raise CertifierError(f"seeded `.lake/packages` must not be a symlink: {dst_pkgs}")
        return

    dst_lake = dst_root / ".lake"
    dst_lake.mkdir(parents=True, exist_ok=True)
    dst_pkgs = dst_lake / "packages"
    if dst_pkgs.is_symlink():
        raise CertifierError(f"refusing to seed through symlink: {dst_pkgs}")
    dst_pkgs.mkdir(parents=True, exist_ok=True)
    pkg_names = (
        manifest_pkgs
        if manifest_pkgs is not None
        else sorted(p.name for p in src_pkgs.iterdir() if p.is_dir())
    )
    for name in pkg_names:
        src_pkg = src_pkgs / name
        if src_pkg.is_dir():
            _seed_package_isolated(src_pkg, dst_pkgs / name)
    src_cfg = src_lake / "config"
    if src_cfg.is_dir() and not (dst_lake / "config").exists():
        _copy_tree_isolated(src_cfg, dst_lake / "config")


def _lake_build(workdir: Path, modules: list[str]) -> None:
    clean = sorted({validate_module_name(m) for m in modules if m.strip()})
    if not clean:
        return
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "4")
    proc = _run_subprocess(["lake", "build", *clean], cwd=workdir, env=env)
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise CertifierError(f"`lake build {' '.join(clean)}` failed in {workdir}:\n{detail}")


def snapshot_from_base_worktree(
    root: Path,
    base_sha: str,
    modules: list[str],
    *,
    packages_root: Path | None = None,
    use_lake: bool = True,
) -> Snapshot:
    """Materialize `base_sha` in a temporary detached worktree, build `modules`, and snapshot."""
    clean = sorted({validate_module_name(m) for m in modules if m.strip()})
    if not clean:
        return Snapshot(modules=(), declarations=())
    if not use_lake:
        raise CertifierError(
            "cannot build temporary base worktree with `--no-lake`; pass `--before-lib-dir` "
            "or `--before-snapshot` instead"
        )
    with tempfile.TemporaryDirectory(prefix="sig-unchanged-base-") as tmp:
        wt_dir = Path(tmp) / "base"
        add = _git(root, "worktree", "add", "--detach", "--", str(wt_dir), base_sha)
        if add.returncode != 0:
            raise CertifierError(
                f"failed to create temporary base worktree at {base_sha}: {add.stderr.strip()}"
            )
        try:
            _seed_isolated_lake_cache(packages_root or root, wt_dir)
            _lake_build(wt_dir, clean)
            return extract_snapshot(
                wt_dir,
                wt_dir / ".lake" / "build" / "lib" / "lean",
                clean,
                use_lake=True,
                exclude_lib_dirs=[root / ".lake" / "build" / "lib" / "lean"],
            )
        finally:
            _git(root, "worktree", "remove", "--force", "--", str(wt_dir))


def load_snapshot_file(path: Path) -> Snapshot:
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise CertifierError(f"failed to read snapshot {path}: {exc}") from exc
    return Snapshot.from_dict(payload)


def save_snapshot_file(path: Path, snapshot: Snapshot) -> None:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            json.dumps(snapshot.to_dict(), indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    except OSError as exc:
        raise CertifierError(f"failed to write snapshot {path}: {exc}") from exc


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Certify that existing public Lean declarations in modified CslibFrontier/ modules "
            "retain identical compiled signatures, exposed bodies, metadata, and standard axioms."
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
        default=None,
        help="git base ref used to discover modified CslibFrontier/ modules (default: origin/main)",
    )
    parser.add_argument(
        "--head",
        default=None,
        help="optional git head ref for module discovery (requires --after-lib-dir or "
        "--after-snapshot)",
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
        help="run `lake build` on target after-modules in --root before snapshotting",
    )
    parser.add_argument(
        "--no-build-check",
        action="store_true",
        help="skip checking `.olean` freshness against source files (recorded in report)",
    )
    parser.add_argument(
        "--packages-root",
        type=Path,
        default=None,
        help="checkout whose `.lake/packages` is seeded (isolated) into the temporary base "
        "worktree",
    )
    parser.add_argument(
        "--no-lake",
        action="store_true",
        help="invoke `lean --run` directly instead of `lake env lean --run`",
    )
    parser.add_argument(
        "--allow-added-lemmas",
        action="store_true",
        help="allow added standard-axiom public theorems/lemmas (reported separately) while "
        "rejecting removed/modified signatures and added non-theorem declarations",
    )
    parser.add_argument(
        "--allow-added-public",
        action="store_true",
        help="allow any added standard-axiom public declaration or export alias (reported "
        "separately)",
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
        if s.endswith(".lean") or "/" in s or "\\" in s:
            result.append(path_to_module(s))
        else:
            result.append(validate_module_name(s))
    if not result:
        raise CertifierError("--modules requires at least one module name")
    return sorted(set(result))


def _validate_cli_args(args: argparse.Namespace, root: Path) -> None:
    if args.base is not None and not args.base.strip():
        raise CertifierError("--base ref must be non-empty")
    if args.head is not None and not args.head.strip():
        raise CertifierError("--head ref must be non-empty")

    if args.snapshot_out is not None:
        bad_flags = [
            flag
            for flag, val in (
                ("--before-snapshot", args.before_snapshot is not None),
                ("--after-snapshot", args.after_snapshot is not None),
                ("--before-lib-dir", args.before_lib_dir is not None),
                ("--after-lib-dir", args.after_lib_dir is not None),
                ("--build-after", args.build_after),
                ("--packages-root", args.packages_root is not None),
                ("--head", args.head is not None),
                ("--allow-added-lemmas", args.allow_added_lemmas),
                ("--allow-added-public", args.allow_added_public),
                ("--strict-axioms", args.strict_axioms),
                ("--ignore-exposed-bodies", args.ignore_exposed_bodies),
                ("--markdown", args.markdown),
                ("--json", args.json),
                ("--output", args.output is not None),
            )
            if val
        ]
        if bad_flags:
            raise CertifierError(
                f"--snapshot-out cannot be combined with {', '.join(bad_flags)}"
            )
        if args.modules is not None and args.base is not None:
            raise CertifierError("--snapshot-out cannot combine --modules with --base")
        if args.modules is None and args.lib_dir is not None:
            default_lib = (root / ".lake" / "build" / "lib" / "lean").resolve()
            if args.lib_dir.resolve() != default_lib:
                raise CertifierError(
                    "--snapshot-out with a non-default --lib-dir requires explicit --modules "
                    "(git --base discovery only lists modified working-tree modules)"
                )
        return

    if args.lib_dir is not None:
        raise CertifierError("--lib-dir is only valid with --snapshot-out")
    if args.before_snapshot is not None and args.before_lib_dir is not None:
        raise CertifierError("cannot combine --before-snapshot with --before-lib-dir")
    if args.after_snapshot is not None and args.after_lib_dir is not None:
        raise CertifierError("cannot combine --after-snapshot with --after-lib-dir")
    if args.build_after and args.after_snapshot is not None:
        raise CertifierError("cannot combine --build-after with --after-snapshot")
    if args.build_after and args.after_lib_dir is not None:
        raise CertifierError("cannot combine --build-after with --after-lib-dir")
    if args.build_after and args.no_lake:
        raise CertifierError("cannot combine --build-after with --no-lake")
    if args.build_after and args.no_build_check:
        raise CertifierError("cannot combine --build-after with --no-build-check")
    if args.head is not None and args.after_snapshot is None and args.after_lib_dir is None:
        raise CertifierError(
            "--head requires --after-lib-dir or --after-snapshot "
            "(without it, --root's working tree would be read instead of --head)"
        )
    if args.head is not None and args.build_after:
        raise CertifierError("cannot combine --head with --build-after")
    if args.packages_root is not None and (
        args.before_snapshot is not None or args.before_lib_dir is not None
    ):
        raise CertifierError(
            "--packages-root is only used when building a temporary base worktree"
        )
    if args.no_lake and args.packages_root is not None:
        raise CertifierError("cannot combine --no-lake with --packages-root")

    both_snaps = args.before_snapshot is not None and args.after_snapshot is not None
    if both_snaps:
        bad_flags = [
            flag
            for flag, val in (
                ("--modules", args.modules is not None),
                ("--base", args.base is not None),
                ("--head", args.head is not None),
                ("--no-lake", args.no_lake),
                ("--no-build-check", args.no_build_check),
            )
            if val
        ]
        if bad_flags:
            raise CertifierError(
                f"comparing pre-captured snapshots cannot be combined with {', '.join(bad_flags)}"
            )
        return

    if args.before_snapshot is None and args.before_lib_dir is None and args.no_lake:
        raise CertifierError(
            "cannot combine --no-lake with temporary base-worktree builds; pass "
            "--before-lib-dir or --before-snapshot"
        )
    if (
        args.modules is not None
        and args.base is not None
        and (args.before_snapshot is not None or args.before_lib_dir is not None)
    ):
        raise CertifierError(
            "cannot combine --modules with --base when --before-lib-dir or --before-snapshot "
            "is supplied"
        )
    if args.modules is not None and args.head is not None and (
        args.before_snapshot is not None or args.before_lib_dir is not None
    ):
        raise CertifierError(
            "cannot combine --modules with --head when --before-lib-dir or --before-snapshot "
            "is supplied"
        )


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    root = args.root.resolve()
    use_lake = not args.no_lake

    try:
        _validate_cli_args(args, root)
        base_ref = args.base if args.base is not None else "origin/main"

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
                _, _, mods = changed_library_modules(root, base_ref)
            check_build_freshness(
                root, lib_dir, mods, use_lake=use_lake, skip_check=args.no_build_check
            )
            snap = extract_snapshot(root, lib_dir, mods, use_lake=use_lake)
            save_snapshot_file(args.snapshot_out, snap)
            summary = {
                "snapshot": str(args.snapshot_out),
                "modules": list(snap.modules),
                "declarations": len(snap.declarations),
                "exports": len(snap.exports),
            }
            print(json.dumps(summary))
            return 0

        # Mode 2: compare two snapshots or build dirs or base worktree.
        if args.before_snapshot is not None and args.after_snapshot is not None:
            before_snap = load_snapshot_file(args.before_snapshot)
            after_snap = load_snapshot_file(args.after_snapshot)
            build_check = "pre-captured JSON snapshots (not checked against sources)"
        else:
            if args.modules:
                before_mods = _normalize_module_args(args.modules)
                after_mods = list(before_mods)
                base_sha = None
            else:
                base_sha, before_mods, after_mods = changed_library_modules(
                    root, base_ref, head_ref=args.head
                )

            after_lib_dir = (
                args.after_lib_dir.resolve()
                if args.after_lib_dir is not None
                else root / ".lake" / "build" / "lib" / "lean"
            )
            before_lib_dir = (
                args.before_lib_dir.resolve() if args.before_lib_dir is not None else None
            )

            freshness_notes: list[str] = []
            if args.before_snapshot is not None:
                before_snap = load_snapshot_file(args.before_snapshot)
                freshness_notes.append("before: pre-captured JSON snapshot")
            elif before_lib_dir is not None:
                b_note = check_build_freshness(
                    root,
                    before_lib_dir,
                    before_mods,
                    use_lake=use_lake,
                    skip_check=args.no_build_check,
                )
                freshness_notes.append(f"before: {b_note}")
                before_snap = extract_snapshot(
                    root,
                    before_lib_dir,
                    before_mods,
                    use_lake=use_lake,
                    exclude_lib_dirs=[after_lib_dir] if args.after_snapshot is None else None,
                )
            else:
                if base_sha is None:
                    base_sha = resolve_merge_base(root, base_ref, args.head or "HEAD")
                before_snap = snapshot_from_base_worktree(
                    root,
                    base_sha,
                    before_mods,
                    packages_root=args.packages_root.resolve() if args.packages_root else None,
                    use_lake=use_lake,
                )
                freshness_notes.append(f"before: built temporary worktree at {base_sha[:12]}")

            if args.after_snapshot is not None:
                after_snap = load_snapshot_file(args.after_snapshot)
                freshness_notes.append("after: pre-captured JSON snapshot")
            else:
                if args.build_after and after_mods:
                    _lake_build(root, after_mods)
                    freshness_notes.append("after: rebuilt via `--build-after`")
                else:
                    a_note = check_build_freshness(
                        root,
                        after_lib_dir,
                        after_mods,
                        use_lake=use_lake,
                        skip_check=args.no_build_check,
                    )
                    freshness_notes.append(f"after: {a_note}")
                after_snap = extract_snapshot(
                    root,
                    after_lib_dir,
                    after_mods,
                    use_lake=use_lake,
                    exclude_lib_dirs=[before_lib_dir] if before_lib_dir is not None else None,
                )
            build_check = "; ".join(freshness_notes)

        report = compare_snapshots(
            before_snap,
            after_snap,
            allow_added_lemmas=args.allow_added_lemmas,
            allow_added_public=args.allow_added_public,
            strict_axioms=args.strict_axioms,
            ignore_exposed_bodies=args.ignore_exposed_bodies,
            build_check=build_check,
        )
        rendered = (
            json.dumps(report.to_dict(), indent=2, sort_keys=True) + "\n"
            if args.json
            else render_markdown(report)
        )
        if args.output is not None:
            try:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(rendered, encoding="utf-8")
            except OSError as exc:
                raise CertifierError(f"failed to write report {args.output}: {exc}") from exc
        sys.stdout.write(rendered)
        return 0 if report.certified else 1
    except CertifierError as exc:
        print(f"check_sig_unchanged: error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
