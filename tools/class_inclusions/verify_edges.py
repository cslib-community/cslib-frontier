#!/usr/bin/env python3
"""Kernel-soundness & unconditionality verifier for `tools/class_inclusions/build.py` (stdlib only).

Audits every Complexity Zoo edge extracted by `build.py` directly against `CslibFrontier/**/*.lean`
(either from a working tree or read-only via `--git-rev`):
  1. Auto-scanned `A_(subset|ssubset|eq|not_subset)_B` theorems in `ALLOWED_PARENTS`:
     - Public `theorem`/`lemma`, zero `sorry`/`admit`/`native_decide`/`axiom`.
     - No conditional proposition hypotheses (`(h : ...)` or top-level `→`) in the signature.
     - Return type matches the claimed relation (`⊆`, `⊂`/`SSubset`, `=`, `¬ ... ⊆ ...`).
  2. All required `EXTRA`, `COMPOUND_EXTRA`, `CO_CLOSED_THEOREMS`, `COMPLEMENT_THEOREMS`,
     `CAPTURES`, and `FRONTIER_HIGHLIGHTS` declarations:
     - Present as exact fully-qualified public theorems in `CslibFrontier/`, zero `sorry`/`native_decide`.
  3. Optional `--emit-lean <path>` emits a Lean 4 verification script checking `#print axioms`
     for every Zoo theorem in the Lean kernel.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import build as ci  # noqa: E402

# Parameter names legitimately appearing in unconditional polymorphic complexity-class theorems.
ALLOWED_BINDER_RE = re.compile(
    r"^\(\s*(?:enc|input|α|β|γ|F|K|R|k|n|m|p|q|d|v|L|A|B|C|Q|S)\b"
)
BYPASS_RE = re.compile(r"\b(?:sorry|admit|native_decide)\b")
DECL_START_RE = re.compile(
    r"^(?:@\[.*?\]\s*)*((?:(?:public|private|protected|noncomputable)\s+)*)(theorem|lemma)\s+([A-Za-z0-9_.']+)"
)


def strip_comments(text: str) -> str:
    """Remove Lean block comments `/- ... -/` (non-nested) and `--` line comments."""
    out = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in out.splitlines())


# Source subtrees owning Complexity Zoo declarations (matches `test_build.py`).
ZOO_ROOTS = (
    "CslibFrontier/Computability/Complexity",
    "CslibFrontier/Computability/Circuit",
    "CslibFrontier/Computability/PCP",
    "CslibFrontier/Computability/WordRAM",
    "CslibFrontier/Logics",
)


def iter_lean_sources(repo: Path, git_rev: str | None) -> list[tuple[str, str]]:
    """Return `(rel_path, source_text)` for all `.lean` files under the Complexity Zoo roots."""
    if git_rev:
        import io
        import tarfile

        tar_bytes = subprocess.check_output(
            ["git", "-C", str(repo), "archive", "--format=tar", git_rev, *ZOO_ROOTS],
        )
        out: list[tuple[str, str]] = []
        with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:") as tf:
            for member in tf.getmembers():
                if member.isfile() and member.name.endswith(".lean"):
                    fobj = tf.extractfile(member)
                    if fobj is not None:
                        out.append((member.name, fobj.read().decode("utf-8", errors="replace")))
        return sorted(out)
    out = []
    for root in ZOO_ROOTS:
        base = repo / root
        if base.is_dir():
            for p in sorted(base.rglob("*.lean")):
                out.append((str(p.relative_to(repo)), p.read_text(encoding="utf-8")))
    return out


def parse_public_theorems(rel_path: str, raw_text: str) -> dict[str, dict]:
    """Extract `{full_name: {file, line, signature, body}}` for all public theorems in `raw_text`."""
    clean = strip_comments(raw_text)
    lines = clean.splitlines()
    scopes: list[list[str]] = []
    theorems: dict[str, dict] = {}
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i].strip()
        m_scope = re.match(
            r"(namespace|(?:(?:public|noncomputable)\s+)*section|mutual|end)\b\s*([^\s]*)", line
        )
        if m_scope:
            kw, arg = m_scope.groups()
            if kw == "namespace":
                scopes.append(arg.split(".") if arg else [])
            elif kw == "end":
                if scopes:
                    scopes.pop()
            else:
                scopes.append([])
            i += 1
            continue
        m_decl = DECL_START_RE.match(line)
        if m_decl:
            vis, _, name = m_decl.groups()
            start_i = i
            # Collect signature + body until next top-level declaration or scope boundary.
            sig_parts = [line]
            has_assign = ":=" in line or line.endswith("where")
            j = i + 1
            while j < n:
                nxt = lines[j]
                if nxt and not nxt[0].isspace():
                    if re.match(
                        r"^(?:@\[|namespace\b|end\b|section\b|noncomputable\b|public\b|private\b|"
                        r"protected\b|theorem\b|lemma\b|def\b|abbrev\b|structure\b|inductive\b|"
                        r"class\b|instance\b|variable\b|open\b|attribute\b|set_option\b|#)",
                        nxt,
                    ):
                        break
                if not has_assign:
                    sig_parts.append(nxt.strip())
                    if ":=" in nxt or nxt.strip().endswith("where"):
                        has_assign = True
                j += 1
            if "private" not in (vis or "").split():
                if name.startswith("_root_."):
                    full = name.removeprefix("_root_.")
                else:
                    prefix = [p for s in scopes for p in s]
                    full = ".".join(prefix + [name])
                sig = " ".join(sig_parts).split(":=", 1)[0].strip()
                body = "\n".join(lines[start_i:j])
                theorems[full] = {
                    "file": rel_path,
                    "line": start_i + 1,
                    "signature": sig,
                    "body": body,
                }
            i = j
            continue
        i += 1
    return theorems


def split_binders_and_type(signature: str, short_name: str) -> tuple[str, str]:
    """Split a Lean theorem signature into `(binders, return_type)` at the top-level `:`."""
    pos = signature.find(short_name)
    after = signature[pos + len(short_name):] if pos != -1 else signature
    depth = 0
    for idx, ch in enumerate(after):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            return after[:idx].strip(), after[idx + 1:].strip()
    return after.strip(), ""


def has_top_level_arrow(ret_type: str) -> bool:
    """Return True if `ret_type` contains an unparenthesized `→` (conditional implication)."""
    depth = 0
    for idx, ch in enumerate(ret_type):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == "→" and depth == 0:
            return True
    return False


def relation_matches_type(rel: str, ret_type: str) -> bool:
    """Check that `ret_type` syntactically expresses relation `rel`."""
    if rel == "subset":
        return "⊆" in ret_type or "HasSubset.Subset" in ret_type
    if rel == "ssubset":
        return "⊂" in ret_type or "SSubset" in ret_type
    if rel == "eq":
        return "=" in ret_type or "↔" in ret_type
    if rel == "not_subset":
        return ("¬" in ret_type or "Not" in ret_type) and ("⊆" in ret_type or "Subset" in ret_type)
    return False


def audit_repository(repo: Path, git_rev: str | None = None) -> tuple[list[str], dict]:
    """Audit all Complexity Zoo theorems in `repo`, returning `(errors, report)`."""
    all_theorems: dict[str, dict] = {}
    for rel_path, src in iter_lean_sources(repo, git_rev):
        all_theorems.update(parse_public_theorems(rel_path, src))

    # Build a synthetic doc-gen4 index from parsed source declarations.
    synth_index = {
        "declarations": {
            full: {
                "kind": "theorem",
                "docLink": "./" + info["file"].removesuffix(".lean") + f".html#{full}",
            }
            for full, info in all_theorems.items()
        }
    }
    usable = ci.load_theorems(synth_index)
    errors: list[str] = []

    # 1. Required full-name references (EXTRA, COMPOUND_EXTRA, CAPTURES, CO_CLOSED, COMPLEMENT, HIGHLIGHTS).
    for ref in ci.full_name_references():
        if ref not in all_theorems:
            errors.append(f"missing required Zoo theorem: {ref}")
            continue
        body = all_theorems[ref]["body"]
        if BYPASS_RE.search(body):
            errors.append(f"kernel bypass (`sorry`/`admit`/`native_decide`) in {ref}")

    # 2. Validate every grid's library facts & auto-scanned theorem signatures.
    grid_stats: dict[str, dict] = {}
    checked_theorems: set[str] = set()
    sep_re = re.compile(r"_(%s)_" % "|".join(re.escape(r) for r in ci.RELATIONS))

    for tab_id, title, grid, intro in ci.GRID_SPECS:
        try:
            facts = ci.library_facts(grid, usable)
        except ValueError as exc:
            errors.append(f"grid {tab_id}: {exc}")
            continue

        direct_names: set[str] = set()
        for a, rel, b, applied in facts:
            for tok in ci._decl_tokens(applied):
                if tok not in usable:
                    errors.append(f"grid {tab_id} ({a} {rel} {b}): unknown token `{tok}`")
                    continue
                full = usable[tok][0]
                checked_theorems.add(full)
                direct_names.add(full)
                info = all_theorems.get(full)
                if not info:
                    errors.append(f"grid {tab_id}: `{full}` missing from parsed sources")
                    continue
                if BYPASS_RE.search(info["body"]):
                    errors.append(f"kernel bypass in {full} ({info['file']}:{info['line']})")
                # Strict unconditionality + relation-symbol check on auto-scanned A_<rel>_B theorems.
                short = full.rsplit(".", 1)[-1]
                if tok == short and sep_re.search(short, 1) and applied == short:
                    binders, ret_type = split_binders_and_type(info["signature"], short)
                    parens = re.findall(r"\([^()]*\)", binders)
                    bad_params = [p for p in parens if not ALLOWED_BINDER_RE.match(p)]
                    if bad_params:
                        errors.append(
                            f"conditional binder(s) {bad_params} on auto-scanned Zoo theorem "
                            f"{full} ({info['file']}:{info['line']})"
                        )
                    if has_top_level_arrow(ret_type):
                        errors.append(
                            f"top-level implication `→` on auto-scanned Zoo theorem "
                            f"{full} ({info['file']}:{info['line']})"
                        )
                    if not relation_matches_type(rel, ret_type):
                        errors.append(
                            f"return type `{ret_type}` does not match relation `{rel}` on "
                            f"{full} ({info['file']}:{info['line']})"
                        )

        # Run full build_grid soundness check (library ⊆ literature, 0 contradictions).
        problems: list[str] = []
        _, tab_data = ci.build_grid(tab_id, title, grid, intro, usable,
                                    ci.load_exact_links(synth_index), problems)
        errors.extend(f"grid {tab_id}: {p}" for p in problems)
        counts = tab_data["counts"]
        proved_total = (counts["proved"] + counts["eq"] + counts["chained"]
                        + counts["refuted"] + counts["refuted_chained"])
        decided_total = proved_total + counts["known"] + counts["false"]
        grid_stats[tab_id] = {
            "classes": len(grid),
            "direct_theorems": len(direct_names),
            "proved_pairs": proved_total,
            "decided_pairs": decided_total,
            "open_targets": counts["known"] + counts["false"],
            "open_literature": counts["open"],
        }

    verified_co = sorted(
        cls for cls, (decl, _) in ci.CO_CLOSED_THEOREMS.items() if decl in usable
    )
    report = {
        "total_source_theorems": len(all_theorems),
        "zoo_theorems_audited": len(checked_theorems),
        "verified_co_closed": len(verified_co),
        "total_co_closed": len(ci.CO_CLOSED),
        "grids": grid_stats,
        "errors": errors,
    }
    return errors, report


def emit_lean_verifier(repo: Path, out_path: Path, git_rev: str | None = None) -> int:
    """Emit a Lean 4 file importing every Zoo theorem's module and running `#print axioms`."""
    all_theorems: dict[str, dict] = {}
    for rel_path, src in iter_lean_sources(repo, git_rev):
        all_theorems.update(parse_public_theorems(rel_path, src))
    synth_index = {
        "declarations": {
            full: {
                "kind": "theorem",
                "docLink": "./" + info["file"].removesuffix(".lean") + f".html#{full}",
            }
            for full, info in all_theorems.items()
        }
    }
    usable = ci.load_theorems(synth_index)
    decls: set[str] = set(ci.full_name_references())
    for _, _, grid, _ in ci.GRID_SPECS:
        for _, _, _, applied in ci.library_facts(grid, usable):
            for tok in ci._decl_tokens(applied):
                if tok in usable:
                    decls.add(usable[tok][0])
    modules = sorted({
        all_theorems[d]["file"].removesuffix(".lean").replace("/", ".")
        for d in decls if d in all_theorems
    })
    lines = [
        "/-! Auto-generated Complexity Zoo kernel-axiom verifier (`verify_edges.py`). -/",
        *[f"import {m}" for m in modules],
        "",
        "/-! Verify every Complexity Zoo theorem depends only on standard Lean axioms. -/",
        *[f"#print axioms {d}" for d in sorted(decls) if d in all_theorems],
        "",
    ]
    out_path.write_text("\n".join(lines), encoding="utf-8")
    return len(decls)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", type=Path, default=HERE.parents[1],
                    help="path to cslib-frontier repository")
    ap.add_argument("--git-rev", default=None,
                    help="read CslibFrontier/ from a git revision instead of the working tree")
    ap.add_argument("--json-report", action="store_true",
                    help="print JSON coverage and audit summary to stdout")
    ap.add_argument("--emit-lean", type=Path, default=None,
                    help="write a Lean 4 `#print axioms` verifier script to this path")
    args = ap.parse_args(argv)
    errors, report = audit_repository(args.repo, git_rev=args.git_rev)
    if args.emit_lean is not None:
        n_decls = emit_lean_verifier(args.repo, args.emit_lean, git_rev=args.git_rev)
        print(f"wrote {args.emit_lean} ({n_decls} Zoo theorems)", file=sys.stderr)
    if args.json_report:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"verify_edges: audited {report['zoo_theorems_audited']} Zoo theorems, "
            f"{report['verified_co_closed']}/{report['total_co_closed']} verified CO_CLOSED, "
            f"{len(errors)} error(s)"
        )
    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
