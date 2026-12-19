#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `scripts/verify_attestations.py` (RFC #18324 prototype)."""
from __future__ import annotations

import contextlib, io, json, sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_attestations as va  # noqa: E402


class VerifyAttestationsTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.att_dir = self.root / "results" / "attestations"

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _write_att(self, topic: str, res_id: str, payload: dict) -> None:
        p = va.attestation_path(self.att_dir, topic, res_id)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(payload), encoding="utf-8")

    def test_verified_stale_unverified_and_orphans(self) -> None:
        entries = [
            {"id": "rfc9497-oprf", "decl": "Cslib.OPRF.realizes", "module": "CslibFrontier.OPRF",
             "topic": "Cryptography/Protocols", "statementHash": "aaaa1111", "sources": []},
            {"id": "toy-double-edited", "decl": "CslibFrontierTests.double_eq_add_a",
             "module": "CslibFrontierTests.Results.ResultAttrPrototype",
             "topic": "Prototype/Tests", "statementHash": "bbbb2222", "sources": []},
            {"id": "newly-merged-thm", "decl": "Cslib.NewThm", "module": "CslibFrontier.NewThm",
             "topic": "circuit complexity", "statement_hash": "cccc3333", "sources": []},
        ]
        self._write_att("Cryptography/Protocols", "rfc9497-oprf", {
            "id": "rfc9497-oprf", "decl": "Cslib.OPRF.realizes", "statement_hash": "aaaa1111",
            "review_tier": "external_agent_reviewed", "reviewer_id": "outside-auditor-1"})
        self._write_att("Prototype/Tests", "toy-double-edited", {
            "id": "toy-double-edited", "decl": "CslibFrontierTests.double_eq_add_a",
            "statement_hash": "oldhash9999", "review_tier": "human_reviewed"})
        self._write_att("Prototype/Tests", "deleted-entry",
                        {"id": "deleted-entry", "statement_hash": "0"})
        report = va.verify_entries(entries, self.att_dir)
        self.assertEqual(report["counts"], {"verified": 1, "stale": 1, "unverified": 1})
        by_id = {r["id"]: r for r in report["results"]}
        self.assertEqual(by_id["rfc9497-oprf"]["status"], "verified")
        self.assertEqual(by_id["toy-double-edited"]["status"], "stale")
        self.assertEqual(by_id["newly-merged-thm"]["status"], "unverified")
        self.assertEqual(report["orphans"], ["prototype/tests/deleted-entry.json"])

    def test_decl_rename_cli_and_guards(self) -> None:
        entries = [{"id": "renamed-thm", "decl": "Cslib.NewName", "module": "CslibFrontier.Mod",
                    "topic": "algorithms", "statementHash": "samehash"}]
        self._write_att("algorithms", "renamed-thm", {
            "id": "renamed-thm", "decl": "Cslib.OldName", "statement_hash": "samehash"})
        self.assertEqual(va.verify_entries(entries, self.att_dir)["results"][0]["status"], "stale")
        hashes = self.root / "hashes.json"
        hashes.write_text(json.dumps({"results": [{
            "id": "pending-thm", "decl": "Cslib.Pending", "module": "CslibFrontier.Pending",
            "topic": "algorithms", "statementHash": "abcd"}]}), encoding="utf-8")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = va.main(["--hashes", str(hashes), "--attestations", str(self.att_dir),
                          "--json", "--fail-on-stale"])
        self.assertEqual((rc, json.loads(buf.getvalue())["counts"]["unverified"]), (0, 1))
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(va.main(["--hashes", str(hashes), "--attestations", str(self.att_dir),
                                      "--fail-on-unverified"]), 1)
        self.assertRaises(ValueError, va.topic_relpath, "../escape")
        self.assertRaises(ValueError, va.attestation_path, self.att_dir, "algorithms", "Bad_ID")

if __name__ == "__main__":
    unittest.main()
