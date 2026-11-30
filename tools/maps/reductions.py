# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Extract complexity problems, completeness theorems, reductions, and `enc_structure` layouts."""

from __future__ import annotations

import re
from pathlib import Path

import common

# Completeness / hardness statement signatures.
_COMPLETE_PATTERNS: list[tuple[re.Pattern[str], str, bool]] = [
    (re.compile(r"\bNPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NP-complete", True),
    (re.compile(r"\bNPHard\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NP-hard", False),
    (re.compile(r"\bcoNPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "coNP-complete", True),
    (re.compile(r"\bcoNPHard\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "coNP-hard", False),
    (re.compile(r"\bPSPACEComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "PSPACE-complete", True),
    (re.compile(r"\bPSPACEHard\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "PSPACE-hard", False),
    (re.compile(r"\bNLComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NL-complete", True),
    (re.compile(r"\bLogSpaceComplete\s+@?NL\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NL-complete", True),
    (re.compile(r"\bLogSpaceComplete\s+@?SL\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "SL-complete", True),
    (re.compile(r"\bLogSpaceComplete\s+@?L\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "L-complete", True),
    (re.compile(r"\bLogSpaceComplete\s+@?P\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "P-complete", True),
    (re.compile(r"\bPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "P-complete", True),
    (re.compile(r"\bEXPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "EXP-complete", True),
    (re.compile(r"\bNEXPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NEXP-complete", True),
    (re.compile(r"\bDPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "DP-complete", True),
    (re.compile(r"\bPPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "PP-complete", True),
    (re.compile(r"\bPolyTimeComplete\s+@?ParityP\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "⊕P-complete", True),
    (re.compile(r"\bPolyTimeComplete\s+@?US\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "US-complete", True),
    (re.compile(r"\bPolyTimeComplete\s+@?PSPACE\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "PSPACE-complete", True),
    (re.compile(r"\bSharpPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-complete (parsimonious)", True),
    (re.compile(r"\bSharpPMetricComplete\s+(\([^)]+\)|\S+)\s+(?:\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-complete (metric)", True),
    (re.compile(r"\bSharpPMetricHard\s+(\([^)]+\)|\S+)\s+(?:\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-hard (metric)", False),
    (re.compile(r"\bCountingTuringComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-complete (Turing)", True),
    (re.compile(r"\bSharpPTuringComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-complete (Turing)", True),
]
_LEVIN_HARD_RE = re.compile(r"\bLevinHard\s+([A-Za-z0-9_.']+)")

# Explicit binary reduction predicates between concrete named problems.
_ARG = r"(\([^()\n]+\)|[A-Za-z0-9_.']+ᶜ?)"
_REDUCTION_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(rf"\bPolyTimeReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ₚ (poly-time many-one)"),
    (re.compile(rf"\bLogSpaceReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ᴸ (log-space many-one)"),
    (re.compile(rf"\bPolyTimeOneOneReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤₁ᵖ (poly-time one-one)"),
    (re.compile(rf"\bLogSpaceOneOneReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤₁ᴸ (log-space one-one)"),
    (re.compile(rf"\bParsimoniousReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ₚₐᵣ (parsimonious #P)"),
    (re.compile(rf"\bMetricReducible\s+{_ARG}\s+{_ARG}\s+(?:\([^()\n]+\)|\S+)\s+{_ARG}\s+{_ARG}"), "≤ₘₑₜ (metric #P)"),
    (re.compile(rf"\bCountingTuringReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ᵀ (#P Turing)"),
    (re.compile(rf"\bPolyTimeTuringReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ᵀᵖ (poly-time Turing)"),
    (re.compile(rf"\bSearchReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ₛ (TFNP search)"),
]
_LEVIN_RED_RE = re.compile(r"\bLevinReduction\s+([A-Za-z0-9_.']+)\s+([A-Za-z0-9_.']+)")
# Reduction call inside proof body: e.g. `ThreeSAT_npHard.mono ...` or `polyTimeReducible_X_Y`.
_PROOF_HARD_CALL_RE = re.compile(r"\b([A-Z][A-Za-z0-9_']*?)_(npHard|coNPHard|pspaceHard|nlHard|pHard|sharpPHard|sharpPMetricHard)\b")
_REDUCE_FN_RE = re.compile(
    r"^(?:public\s+)?(?:noncomputable\s+)?def\s+(?:reduce|to)([A-Z][A-Za-z0-9_]*)\b.*?:\s*"
    r"([A-Z][A-Za-z0-9_.']*)\s*→\s*([A-Z][A-Za-z0-9_.']*)",
    re.MULTILINE,
)

_THM_HEADER_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s*)*(?:public\s+)?(?:noncomputable\s+)?(theorem|def)\s+"
    r"([A-Za-z_][A-Za-z0-9_.']*)((?:(?!:=)[\s\S]){0,420}?):\s*((?:(?!:=|\bwhere\b)[\s\S]){1,360}?)(?::=|\bwhere\b)",
    re.MULTILINE,
)
_ENC_STRUCT_RE = re.compile(
    r"(?:/--\s*(.*?)\s*-/\s*)?^enc_structure\s+([A-Za-z0-9_']+)([^:\n]*):\s*([A-Za-z0-9_.']+)\s+where\s*\n"
    r"((?:[ \t]+[^\n]+\n?)+)",
    re.MULTILINE | re.DOTALL,
)
_STRUCT_DEF_RE = re.compile(
    r"^structure\s+([A-Za-z0-9_']+)[^\n]*\bwhere\b\n((?:(?:[ \t]+.*|)\n)*?)(?=^(?:deriving|end|section|namespace|/--|@|public|private|def|abbrev|theorem|structure|enc_structure|\Z))",
    re.MULTILINE,
)
_FIELD_PAIR_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(\([^)\n]+\)|[^,\n]+)")

# Generic type/set variables to exclude when matching concrete named problems.
_GENERIC_VARS = frozenset({
    "A", "B", "C", "D", "L", "L'", "L₁", "L₂", "M", "P", "Q", "R", "S", "T", "X", "Y", "Z",
    "f", "g", "h", "s", "t", "x", "y", "∅", "Set.univ", "compl", "language", "encodedLanguage",
    "yesSet", "noSet", "target", "source", "self", "other", "pad", "padded", "inst",
})


def _clean_problem_token(raw: str, mod_hint: str = "") -> str | None:
    s = raw.strip()
    if s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    # Strip trailing simple parameter like `KColoring k` -> `KColoring`, `KSAT 3` -> `KSAT 3`.
    parts = s.split()
    if len(parts) == 2 and re.fullmatch(r"\d+", parts[1]):
        head = parts[0]
        suffix = f"({parts[1]})"
    elif len(parts) >= 2 and re.fullmatch(r"[a-zκδϵε0-9_']+", parts[1]) and len(parts) == 2:
        head = parts[0]
        suffix = ""
    elif len(parts) == 1:
        head = parts[0]
        suffix = ""
    else:
        return None
    comp = ""
    if head.endswith("ᶜ"):
        comp = "ᶜ"
        head = head[:-1]
    if head.endswith(".npRelation"):
        head = head[: -len(".npRelation")]
    if head in ("npRelation", "relation", "problem", "lang") and mod_hint:
        head = mod_hint
    if "." in head:
        segs = head.split(".")
        if segs[-1] in ("language", "set", "problem", "decision"):
            head = segs[-2]
        else:
            head = segs[-1]
    if not head or head in _GENERIC_VARS or len(head) < 2:
        return None
    if not (head[0].isupper() or head.startswith(("co", "zeroOne", "int", "bipartite", "sharp"))):
        return None
    if any(ch in head for ch in ("(", ")", "{", "}", "↦", "→", "⁻¹", "[", "]")):
        return None
    # Normalize `zeroOnePermanent` etc.
    return head + suffix + comp


def _clean_enc(raw: str) -> str:
    s = re.sub(r"\s+", " ", raw.strip())
    if s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    return s


def _module_problem_hint(rel: str) -> str:
    parts = rel.removesuffix(".lean").split("/")
    if "Problems" in parts:
        idx = parts.index("Problems")
        if idx + 1 < len(parts):
            name = parts[idx + 1]
            if name not in ("Graph", "UGraph"):
                return name
    return ""


def _parse_struct_field_types(text: str) -> dict[str, dict[str, tuple[str, str]]]:
    """Return `{StructName: {field: (lean_type, field_doc)}}` within one file."""
    out: dict[str, dict[str, tuple[str, str]]] = {}
    for m in _STRUCT_DEF_RE.finditer(text):
        sname, body = m.group(1), m.group(2)
        fields: dict[str, tuple[str, str]] = {}
        doc_buf = ""
        for raw in body.splitlines():
            s = raw.strip()
            if s.startswith("deriving "):
                break
            dm = re.match(r"^/--\s*(.*?)\s*-/$", s)
            if dm:
                doc_buf = dm.group(1)
                continue
            if s.startswith("/--"):
                doc_buf = s[3:].strip()
                continue
            if doc_buf and "-/" in s and ":" not in s.split("-/", 1)[-1]:
                doc_buf += " " + s.split("-/", 1)[0].strip()
                continue
            fm = re.match(r"^([a-zA-Z_][a-zA-Z0-9_']*)\s*:\s*(.+)$", s)
            if fm and fm.group(1) != "deriving":
                ftype = fm.group(2).split(":=")[0].strip()
                fields[fm.group(1)] = (ftype, doc_buf)
                doc_buf = ""
        if fields:
            out[sname] = fields
    return out


def extract(repo: Path, doc_index: common.DocIndex, bib: dict[str, dict],
            guide_links: dict[str, dict]) -> dict:
    """Scan `CslibFrontier/Computability/{Complexity,PCP,MCSP}` for reductions & encodings."""
    roots = [
        repo / "CslibFrontier" / "Computability" / "Complexity",
        repo / "CslibFrontier" / "Computability" / "PCP",
        repo / "CslibFrontier" / "Computability" / "MCSP",
    ]
    encodings: list[dict] = []
    enc_by_name: dict[str, dict] = {}
    problems: dict[str, dict] = {}
    edges: list[dict] = []
    seen_edges: set[tuple[str, str, str, str]] = set()
    # Track explicit proof-level reductions when a file proves `B_npHard` from `A_npHard` without a
    # standalone `polyTimeReducible_A_B` theorem.
    inferred_candidates: list[tuple[str, str, str, str, int, str]] = []

    def ensure_problem(name: str, rel: str, title: str, summary: str, enc: str = "") -> dict:
        p = problems.get(name)
        if p is None:
            guide = guide_links.get(rel)
            p = {
                "id": name,
                "module": rel,
                "apiHref": common.module_api_href(rel),
                "title": title or name,
                "summary": summary,
                "encoding": enc,
                "classes": [],
                "completeness": [],
                "levinHard": False,
                "guide": guide,
            }
            problems[name] = p
        else:
            # Prefer canonical `Problems/<Name>.lean` metadata over helper submodules.
            if f"/Problems/{name}.lean" in rel:
                p["module"] = rel
                p["apiHref"] = common.module_api_href(rel)
                if title:
                    p["title"] = title
                if summary:
                    p["summary"] = summary
            if enc and not p["encoding"]:
                p["encoding"] = enc
            if not p["guide"] and guide_links.get(rel):
                p["guide"] = guide_links[rel]
        return p

    for root in roots:
        if not root.is_dir():
            continue
        for path in sorted(root.rglob("*.lean")):
            rel = str(path.relative_to(repo))
            text = path.read_text(encoding="utf-8", errors="replace")
            mod_title, mod_summary, _ = common.parse_module_header(text)
            hint = _module_problem_hint(rel)

            # 1. Extract `enc_structure` records and field layouts.
            if "enc_structure " in text:
                struct_fields = _parse_struct_field_types(text)
                for em in _ENC_STRUCT_RE.finditer(text):
                    edoc, ename, eparams, stype, fblock = em.groups()
                    line_no = text.count("\n", 0, em.start(2)) + 1
                    short_struct = stype.rsplit(".", 1)[-1]
                    sfields = struct_fields.get(short_struct, {})
                    fields = []
                    for fm in _FIELD_PAIR_RE.finditer(fblock):
                        fname = fm.group(1)
                        fenc = _clean_enc(fm.group(2).rstrip(","))
                        ftype, fdoc = sfields.get(fname, ("", ""))
                        fields.append({
                            "name": fname,
                            "enc": fenc,
                            "type": ftype,
                            "doc": fdoc,
                        })
                    if fields:
                        # `enc_structure` frames every field except the last.
                        for i, fld in enumerate(fields):
                            fld["framed"] = i < len(fields) - 1
                        _, api_href = doc_index.resolve(rel, ename)
                        rec = {
                            "name": ename,
                            "params": re.sub(r"\s+", " ", eparams).strip(),
                            "struct": stype,
                            "doc": re.sub(r"\s+", " ", (edoc or "")).strip(),
                            "fields": fields,
                            "module": rel,
                            "line": line_no,
                            "apiHref": api_href,
                        }
                        encodings.append(rec)
                        enc_by_name.setdefault(ename, rec)

            # Fast pre-filter before running multiline theorem header regex.
            has_comp = any(k in text for k in (
                "Complete", "Hard", "Reducible", "LevinReduction",
            ))
            if not has_comp:
                continue

            # Precompute line offsets for O(log n) line number lookup.
            newlines = [i for i, ch in enumerate(text) if ch == "\n"]

            def line_at(pos: int) -> int:
                lo, hi = 0, len(newlines)
                while lo < hi:
                    mid = (lo + hi) // 2
                    if newlines[mid] < pos:
                        lo = mid + 1
                    else:
                        hi = mid
                return lo + 1

            for tm in _THM_HEADER_RE.finditer(text):
                # Skip private declarations.
                line_start = text.rfind("\n", 0, tm.start()) + 1
                if "private " in text[line_start:tm.start() + 20]:
                    continue
                dkind, dname, dparams, dtype = tm.groups()
                dtype_flat = re.sub(r"\s+", " ", dtype).strip()
                # Skip conditional implications (`→` in conclusion or reduction hypothesis in params).
                if " → " in dtype_flat or " ↔ " in dtype_flat:
                    continue
                if any(k in dparams for k in ("Hard", "Complete", "Reducible", "Reduction", "⊆")):
                    continue
                lno = line_at(tm.start(2))

                # 2a. Completeness / hardness theorems.
                for pat, cls_label, is_complete in _COMPLETE_PATTERNS:
                    cm = pat.search(dtype_flat)
                    if not cm:
                        continue
                    enc_s = _clean_enc(cm.group(1))
                    prob = _clean_problem_token(cm.group(2), hint)
                    if not prob:
                        continue
                    p = ensure_problem(prob, rel, mod_title, mod_summary, enc_s)
                    if cls_label not in p["classes"]:
                        # Replace `X-hard` if `X-complete` arrives.
                        if is_complete:
                            base_cls = cls_label.split("-complete")[0]
                            p["classes"] = [c for c in p["classes"] if c != f"{base_cls}-hard"]
                        else:
                            base_cls = cls_label.split("-hard")[0]
                            if any(c.startswith(f"{base_cls}-complete") for c in p["classes"]):
                                break
                        p["classes"].append(cls_label)
                    full_d, api_href = doc_index.resolve(rel, dname)
                    p["completeness"].append({
                        "kind": cls_label,
                        "decl": full_d,
                        "short": dname,
                        "encoding": enc_s,
                        "module": rel,
                        "line": lno,
                        "apiHref": api_href,
                    })
                    # Inspect the immediately following proof snippet (≤ 350 chars) to see which
                    # earlier `Src_npHard` theorem this hardness proof chains through!
                    if not is_complete:
                        proof_snip = text[tm.end(): tm.end() + 420]
                        for pm in _PROOF_HARD_CALL_RE.finditer(proof_snip):
                            src_prob = pm.group(1)
                            if src_prob != prob and src_prob not in _GENERIC_VARS:
                                inferred_candidates.append(
                                    (src_prob, prob, dname, rel, lno, enc_s)
                                )
                    break

                # 2b. LevinHard certificates.
                lm = _LEVIN_HARD_RE.search(dtype_flat)
                if lm:
                    prob = _clean_problem_token(lm.group(1), hint)
                    if prob:
                        p = ensure_problem(prob, rel, mod_title, mod_summary)
                        p["levinHard"] = True
                        if "Levin-hard (FNP)" not in p["classes"]:
                            p["classes"].append("Levin-hard (FNP)")
                        full_d, api_href = doc_index.resolve(rel, dname)
                        p["completeness"].append({
                            "kind": "Levin-hard (FNP)",
                            "decl": full_d,
                            "short": dname,
                            "encoding": p["encoding"],
                            "module": rel,
                            "line": lno,
                            "apiHref": api_href,
                        })

                # 2c. Explicit problem-to-problem reduction theorems.
                for rpat, rkind in _REDUCTION_PATTERNS:
                    rm = rpat.search(dtype_flat)
                    if not rm:
                        continue
                    enc_a, enc_b, raw_a, raw_b = rm.groups()
                    pa = _clean_problem_token(raw_a, hint)
                    pb = _clean_problem_token(raw_b, hint)
                    if not pa or not pb or pa == pb:
                        continue
                    key = (pa, pb, rkind, dname)
                    if key in seen_edges:
                        break
                    seen_edges.add(key)
                    ensure_problem(pa, rel, "", "", _clean_enc(enc_a))
                    ensure_problem(pb, rel, mod_title, mod_summary, _clean_enc(enc_b))
                    full_d, api_href = doc_index.resolve(rel, dname)
                    edges.append({
                        "from": pa,
                        "to": pb,
                        "kind": rkind,
                        "decl": full_d,
                        "short": dname,
                        "encFrom": _clean_enc(enc_a),
                        "encTo": _clean_enc(enc_b),
                        "module": rel,
                        "line": lno,
                        "apiHref": api_href,
                        "explicit": True,
                    })
                    break

                # 2d. Explicit Levin search reductions.
                lrm = _LEVIN_RED_RE.search(dtype_flat)
                if lrm:
                    pa = _clean_problem_token(lrm.group(1), hint)
                    pb = _clean_problem_token(lrm.group(2), hint)
                    if pa and pb and pa != pb:
                        rkind = "≤_Levin (witness-preserving)"
                        key = (pa, pb, rkind, dname)
                        if key not in seen_edges:
                            seen_edges.add(key)
                            ensure_problem(pa, rel, "", "")
                            ensure_problem(pb, rel, mod_title, mod_summary)
                            full_d, api_href = doc_index.resolve(rel, dname)
                            edges.append({
                                "from": pa,
                                "to": pb,
                                "kind": rkind,
                                "decl": full_d,
                                "short": dname,
                                "encFrom": problems[pa]["encoding"],
                                "encTo": problems[pb]["encoding"],
                                "module": rel,
                                "line": lno,
                                "apiHref": api_href,
                                "explicit": True,
                            })

    # Add hardness-chain reductions (clearly marked `via hardness proof`) when no explicit edge
    # already connects `(src, dst)` — this captures classic Karp steps written as
    # `theorem Partition_npHard := SubsetSum_npHard.of_polyTimeReducible ...`.
    direct_pairs = {(e["from"], e["to"]) for e in edges}
    for src, dst, dname, rel, lno, enc_to in inferred_candidates:
        if src not in problems or dst not in problems or (src, dst) in direct_pairs:
            continue
        direct_pairs.add((src, dst))
        full_d, api_href = doc_index.resolve(rel, dname)
        edges.append({
            "from": src,
            "to": dst,
            "kind": "≤ₚ (in hardness proof)",
            "decl": full_d,
            "short": dname,
            "encFrom": problems[src]["encoding"],
            "encTo": enc_to or problems[dst]["encoding"],
            "module": rel,
            "line": lno,
            "apiHref": api_href,
            "explicit": False,
        })

    # Also record Cook–Levin root entry on `SAT` if present.
    cook_rel = "CslibFrontier/Computability/Complexity/CookLevin/Completeness.lean"
    if (repo / cook_rel).is_file() and "SAT" in problems:
        cook_txt = (repo / cook_rel).read_text(encoding="utf-8", errors="replace")
        ct, cs, _ = common.parse_module_header(cook_txt)
        if not problems["SAT"]["summary"]:
            problems["SAT"]["title"] = ct or "SAT (Cook–Levin)"
            problems["SAT"]["summary"] = cs
        if not problems["SAT"]["guide"] and guide_links.get(cook_rel):
            problems["SAT"]["guide"] = guide_links[cook_rel]

    # Attach matching `enc_structure` metadata name onto each problem when its encoding references one.
    for p in problems.values():
        enc_tok = p["encoding"].split()[0] if p["encoding"] else ""
        p["encStruct"] = enc_tok if enc_tok in enc_by_name else ""
        # Deduplicate completeness records by `(kind, short)`.
        dedup = []
        seen_c = set()
        for c in p["completeness"]:
            ck = (c["kind"], c["short"])
            if ck not in seen_c:
                seen_c.add(ck)
                dedup.append(c)
        p["completeness"] = dedup

    # Keep problems that either have a completeness/hardness theorem or participate in a reduction.
    connected = {e["from"] for e in edges} | {e["to"] for e in edges}
    problem_list = sorted(
        (p for p in problems.values() if p["completeness"] or p["id"] in connected),
        key=lambda p: (-(sum(1 for e in edges if e["from"] == p["id"] or e["to"] == p["id"])),
                       p["id"].lower()),
    )
    edges.sort(key=lambda e: (e["from"].lower(), e["to"].lower(), e["kind"]))
    encodings.sort(key=lambda r: r["name"].lower())

    return {
        "problems": problem_list,
        "edges": edges,
        "encodings": encodings,
        "stats": {
            "problems": len(problem_list),
            "completeProblems": sum(1 for p in problem_list if p["completeness"]),
            "edges": len(edges),
            "explicitEdges": sum(1 for e in edges if e["explicit"]),
            "encodings": len(encodings),
            "guideCovered": sum(1 for p in problem_list if p["guide"]),
        },
    }
