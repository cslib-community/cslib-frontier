#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Verify async primary-source attestations against exported Lean statement hashes (RFC #18324)."""
from __future__ import annotations

import argparse, json, re, sys
from pathlib import Path

SLUG_RE = re.compile(r"^[a-z0-9]+(?:-[a-z0-9]+)*$")


def topic_relpath(topic: str) -> Path:
    """Map a topic (e.g. `Cryptography/Protocols`) to a traversal-safe relative path."""
    parts = []
    for raw in topic.split("/"):
        s = raw.strip()
        slug = "" if s in ("", ".", "..") else re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-")
        if not slug:
            raise ValueError(f"Invalid topic path segment in {topic!r}")
        parts.append(slug)
    return Path(*parts)


def attestation_path(attestations_dir: Path, topic: str, result_id: str) -> Path:
    """Return `<attestations_dir>/<topic>/<id>.json` after validating slug and topic segments."""
    if not SLUG_RE.fullmatch(result_id):
        raise ValueError(f"Invalid result id: {result_id!r}")
    return attestations_dir / topic_relpath(topic) / f"{result_id}.json"


def load_exported_hashes(source: Path | str) -> list[dict]:
    """Load exported result entries from a JSON file path or `'-'` (stdin)."""
    text = sys.stdin.read() if str(source) == "-" else Path(source).read_text(encoding="utf-8")
    data = json.loads(text)
    if isinstance(data, dict) and isinstance(data.get("results"), list):
        return data["results"]
    if isinstance(data, list):
        return data
    raise ValueError("Expected a JSON list or {'results': [...]} object")


def verify_entries(entries: list[dict], attestations_dir: Path) -> dict:
    """Classify every registered result as `verified`, `stale`, or `unverified`."""
    counts = {"verified": 0, "stale": 0, "unverified": 0}
    records, expected = [], set()
    for entry in entries:
        res_id, topic, decl = entry["id"], entry["topic"], entry["decl"]
        cur_hash = (entry.get("statement_hash") or entry.get("statementHash") or "").strip()
        if not cur_hash:
            raise ValueError(f"Missing statement hash in record: {entry!r}")
        att_file = attestation_path(attestations_dir, topic, res_id)
        expected.add(att_file.resolve())
        rec = {"id": res_id, "decl": decl, "module": entry.get("module", ""),
               "topic": topic, "current_hash": cur_hash, "attestation_path": str(att_file)}
        if not att_file.is_file():
            rec.update(status="unverified", reason="no attestation file recorded yet")
        else:
            att = json.loads(att_file.read_text(encoding="utf-8"))
            att_hash = att.get("statement_hash") or att.get("statementHash")
            rec.update(attested_hash=att_hash, review_tier=att.get("review_tier"),
                       reviewer_id=att.get("reviewer_id"), commit_sha=att.get("commit_sha"))
            if att.get("id") not in (None, res_id):
                rec.update(status="stale", reason=f"attestation id mismatch ({att['id']!r})")
            elif att.get("decl") not in (None, decl):
                rec.update(status="stale", reason=f"declaration changed ({att['decl']} -> {decl})")
            elif att_hash != cur_hash:
                rec.update(status="stale", reason="statement_hash mismatch")
            else:
                rec.update(status="verified", reason="statement_hash matches attestation")
        counts[rec["status"]] += 1
        records.append(rec)
    orphans = [p.relative_to(attestations_dir).as_posix()
               for p in sorted(attestations_dir.rglob("*.json"))
               if p.resolve() not in expected] if attestations_dir.is_dir() else []
    return {"counts": counts, "results": records, "orphans": orphans}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hashes", required=True, help="Exported JSON file or '-' for stdin")
    parser.add_argument("--attestations", type=Path, default=Path("results/attestations"))
    parser.add_argument("--json", action="store_true", dest="as_json")
    parser.add_argument("--fail-on-stale", action="store_true")
    parser.add_argument("--fail-on-unverified", action="store_true")
    args = parser.parse_args(argv)
    report = verify_entries(load_exported_hashes(args.hashes), args.attestations)
    if args.as_json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        c = report["counts"]
        print(f"verified={c['verified']} stale={c['stale']} unverified={c['unverified']}")
        for r in report["results"]:
            print(f"  [{r['status']}] {r['id']} ({r['decl']}): {r['reason']}")
    bad = (args.fail_on_stale and report["counts"]["stale"] > 0) or (
        args.fail_on_unverified and report["counts"]["unverified"] > 0)
    return 1 if bad else 0
if __name__ == "__main__":
    raise SystemExit(main())
