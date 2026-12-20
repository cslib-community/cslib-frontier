# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Living edition helpers for `viz/textbooks.html` and `viz/standards.html`.

Provides three shared, deterministic, source-only enrichments reused by both explorers:

1. **Lean declaration signatures (`extract_decl_sigs`)**: delegates to `repo_meta.TheoremExtractor`
   so textbook rows and cryptographic standards display syntax-highlighted Lean statements without
   duplicating Lean signature parsing.
2. **Verified interactive playground deep-links (`playground_modules`)**: inspects
   `tools/playground/build.py` and `tools/playground/site/*.js` directly so every emitted
   `../playground/#lab=...` link corresponds to a real sandbox mirroring that exact module.
3. **Zero-false-positive necessity / counterexample companions (`counterexample_index`)**: links
   same-module `counterexample`/`necessity` theorems and dedicated sibling `*Counterexample*.lean`
   / `*Necessity*.lean` modules that directly import the target module within the same subsystem.
"""

from __future__ import annotations

from collections import Counter, defaultdict
import importlib.util
from pathlib import Path
import re
from typing import Iterable

import repo_meta as rm

_IMPORT_LINE_RE = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(CslibFrontier\.[A-Za-z0-9_.]+)\b"
)
_CE_NEEDLES = ("counterexample", "necessity")
_MAX_CE_PER_MODULE = 6


def _is_ce_token(text: str) -> bool:
    low = text.lower()
    return any(needle in low for needle in _CE_NEEDLES)


def _direct_frontier_imports(path: Path) -> list[str]:
    """Return direct `CslibFrontier.*` module imports (short names) from a Lean file header."""
    try:
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return []
    imports: list[str] = []
    seen: set[str] = set()
    block_depth = 0
    for raw in lines:
        s = raw.strip()
        if block_depth > 0:
            block_depth += s.count("/-") - s.count("-/")
            if block_depth < 0:
                block_depth = 0
            continue
        if not s or s.startswith("--"):
            continue
        if s.startswith("/-"):
            block_depth += s.count("/-") - s.count("-/")
            if block_depth < 0:
                block_depth = 0
            continue
        if s == "module" or s.startswith("prelude"):
            continue
        m = _IMPORT_LINE_RE.match(raw)
        if m:
            short = m.group(1).removeprefix("CslibFrontier.")
            if short not in seen:
                seen.add(short)
                imports.append(short)
            continue
        if re.match(r"^(?:(?:public|private|meta)\s+)*import\b", s):
            continue
        break
    return imports


def _load_playground_build_module(repo: Path):
    """Load `tools/playground/build.py` in isolation without polluting `sys.modules`."""
    build_py = repo / "tools" / "playground" / "build.py"
    if not build_py.is_file():
        return None
    spec = importlib.util.spec_from_file_location("_cslib_viz_playground_build", build_py)
    if spec is None or spec.loader is None:
        return None
    mod = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(mod)
    except Exception:
        return None
    return mod


def playground_modules(repo: Path) -> dict[str, list[str]]:
    """Map verified `CslibFrontier` short module names to `[lab_id, lab_tab_title]`.

    Reads `LAB_CATALOG` and `extract_referenced_targets` directly from `tools/playground/build.py`
    and only emits links for modules that exist in `repo` and are referenced by the lab's JS asset.
    """
    pg = _load_playground_build_module(repo)
    site_dir = repo / "tools" / "playground" / "site"
    if pg is None or not site_dir.is_dir():
        return {}

    catalog = getattr(pg, "LAB_CATALOG", ())
    extract = getattr(pg, "extract_referenced_targets", None)
    if not catalog or not callable(extract):
        return {}

    lab_order: dict[str, int] = {}
    lab_titles: dict[str, str] = {}
    lab_mods: dict[str, list[str]] = {}
    ns_counts: dict[str, Counter[str]] = {}

    for idx, entry in enumerate(catalog):
        lab_id = str(entry.get("id") or "").strip()
        if not lab_id:
            continue
        js_path = site_dir / f"{lab_id}.js"
        if not js_path.is_file():
            continue
        try:
            src = js_path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        mods, _ = extract({js_path.name: src})
        valid: list[str] = []
        counts: Counter[str] = Counter()
        for rel in sorted(mods):
            if not rel.startswith("CslibFrontier/") or not rel.endswith(".lean"):
                continue
            if not (repo / rel).is_file():
                continue
            short = rel.removeprefix("CslibFrontier/").removesuffix(".lean").replace("/", ".")
            valid.append(short)
            ns = ".".join(short.split(".")[:2])
            counts[ns] += 1
        if valid:
            lab_order[lab_id] = idx
            lab_titles[lab_id] = str(entry.get("tab") or entry.get("title") or lab_id)
            lab_mods[lab_id] = valid
            ns_counts[lab_id] = counts

    candidates: dict[str, list[str]] = defaultdict(list)
    for lab_id, mods in lab_mods.items():
        for short in mods:
            candidates[short].append(lab_id)

    out: dict[str, list[str]] = {}
    for short, labs in sorted(candidates.items()):
        ns = ".".join(short.split(".")[:2])
        best = max(labs, key=lambda lid: (ns_counts[lid][ns], -lab_order[lid]))
        out[short] = [best, lab_titles[best]]
    return out


def counterexample_index(
    repo: Path,
    lib_meta: rm.LibraryIndex | None,
) -> dict[str, list[list]]:
    """Map `short_mod` -> companion necessity / counterexample entries `[name, ce_short_mod, line]`.

    Only attaches entries with a verified formal relationship:
    1. Same-module public `theorem`/`lemma` declarations whose leaf name contains
       `counterexample` or `necessity`.
    2. Dedicated sibling `*Counterexample*.lean` or `*Necessity*.lean` modules under
       `CslibFrontier/` that live in the same subsystem namespace (depth >= 2) and directly
       import the target module.
    """
    if lib_meta is None:
        return {}

    by_mod: dict[str, list[tuple[str, str, int]]] = defaultdict(list)
    thms_by_short_mod: dict[str, list[tuple[str, int]]] = defaultdict(list)

    for full_name, (full_mod, kind, line) in lib_meta.decl_map.items():
        if kind != "t" or not full_mod.startswith("CslibFrontier."):
            continue
        short_mod = full_mod.removeprefix("CslibFrontier.")
        thms_by_short_mod[short_mod].append((full_name, int(line)))
        leaf = full_name.rsplit(".", 1)[-1]
        if _is_ce_token(leaf):
            by_mod[short_mod].append((full_name, short_mod, int(line)))

    frontier_dir = repo / "CslibFrontier"
    if frontier_dir.is_dir():
        for path in sorted(frontier_dir.rglob("*.lean")):
            if not _is_ce_token(path.stem):
                continue
            rel = path.relative_to(repo).as_posix()
            ce_short = rel.removeprefix("CslibFrontier/").removesuffix(".lean").replace("/", ".")
            parts = ce_short.split(".")
            if len(parts) < 3:
                continue
            ce_parent = ".".join(parts[:-1])
            mod_thms = sorted(thms_by_short_mod.get(ce_short, ()), key=lambda t: (t[1], t[0]))
            ce_thms = [t for t in mod_thms if _is_ce_token(t[0].rsplit(".", 1)[-1])]
            picked = (ce_thms or mod_thms)[:3]
            if not picked:
                continue
            for target_short in _direct_frontier_imports(path):
                if target_short == ce_short:
                    continue
                if target_short == ce_parent or target_short.startswith(ce_parent + "."):
                    for fn, ln in picked:
                        by_mod[target_short].append((fn, ce_short, ln))

    out: dict[str, list[list]] = {}
    for short_mod, entries in sorted(by_mod.items()):
        dedup: list[list] = []
        seen: set[tuple[str, str]] = set()
        for fn, ce_mod, ln in sorted(entries, key=lambda x: (x[1] != short_mod, x[1], x[2], x[0])):
            key = (fn, ce_mod)
            if key in seen:
                continue
            seen.add(key)
            dedup.append([fn, ce_mod, ln])
            if len(dedup) >= _MAX_CE_PER_MODULE:
                break
        if dedup:
            out[short_mod] = dedup
    return out


def counterexamples_for_modules(
    ce_index: dict[str, list[list]],
    short_mods: Iterable[str],
    exclude_names: Iterable[str] = (),
    *,
    limit: int = _MAX_CE_PER_MODULE,
) -> list[list]:
    """Collect deduplicated companion necessity counterexamples across `short_mods`."""
    excluded = set(exclude_names)
    seen: set[tuple[str, str]] = set()
    out: list[list] = []
    for mod in short_mods:
        short = mod.removeprefix("CslibFrontier.")
        for entry in ce_index.get(short, ()):
            fn, ce_mod, ln = entry[0], entry[1], entry[2]
            if fn in excluded or fn.rsplit(".", 1)[-1] in excluded:
                continue
            key = (fn, ce_mod)
            if key in seen:
                continue
            seen.add(key)
            out.append([fn, ce_mod, ln])
            if len(out) >= limit:
                return out
    return out


def extract_decl_sigs(
    repo: Path,
    lib_meta: rm.LibraryIndex | None,
    pairs: Iterable[tuple[str, str]],
    *,
    max_sig_chars: int = 480,
    include_doc: bool = False,
) -> dict[str, list]:
    """Extract compact Lean declaration signatures keyed by `f"{full_mod}:{full_name}"`.

    Returns `[line, sig]` (or `[line, sig, doc]` when `include_doc=True` and a docstring exists).
    """
    if lib_meta is None:
        return {}
    extractor = rm.TheoremExtractor(repo, lib_meta)
    out: dict[str, list] = {}
    for full_mod, full_name in sorted(set(pairs)):
        if not full_mod or not full_name:
            continue
        info = extractor.extract(full_name, full_mod)
        sig = info.get("sig") or ""
        if not sig:
            continue
        if len(sig) > max_sig_chars:
            sig = sig[:max(1, max_sig_chars - 2)].rstrip() + " …"
        line = int(info.get("line") or 0)
        entry: list = [line, sig]
        if include_doc and info.get("doc"):
            entry.append(info["doc"])
        out[f"{full_mod}:{full_name}"] = entry
    return out
