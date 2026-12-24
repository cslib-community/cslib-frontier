# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for nightly crypto test-vector pin verification, summary gating, and workflow."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CV_DIR = ROOT / "scripts" / "crypto_vectors"
sys.path.insert(0, str(CV_DIR))
import fetch_and_verify as fav  # noqa: E402

SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
COMMIT_RE = re.compile(r"^[0-9a-f]{40}$")


class CryptoVectorPinTests(unittest.TestCase):
    """Validate pinned manifests, fail-closed SHA-256 verification, and regression gating."""

    def test_wycheproof_pin_manifest_schema(self):
        pin = json.loads((CV_DIR / "wycheproof_pin.json").read_text(encoding="utf-8"))
        self.assertTrue(str(pin["source_repo"]).startswith("https://"))
        self.assertRegex(str(pin["commit"]), COMMIT_RE)
        self.assertRegex(str(pin["license_file_sha256"]), SHA256_RE)
        self.assertTrue(pin["data_only_fetch"])
        self.assertGreaterEqual(len(pin["vector_files"]), 15)
        for rel, meta in pin["vector_files"].items():
            self.assertFalse(rel.startswith("/"))
            self.assertNotIn("..", Path(rel).parts)
            self.assertRegex(str(meta["sha256"]), SHA256_RE)

    def test_acvp_rfc_pin_manifest_schema(self):
        pin = json.loads((CV_DIR / "acvp_rfc_pin.json").read_text(encoding="utf-8"))
        repos = pin["repositories"]
        self.assertIn("usnistgov/ACVP-Server", repos)
        for key, meta in repos.items():
            self.assertTrue(str(meta["url"]).startswith("https://"), key)
            self.assertRegex(str(meta["commit_sha"]), COMMIT_RE, key)
            if "suites" in meta:
                for suite_name, digests in meta["suites"].items():
                    self.assertRegex(str(digests["internalProjection_sha256"]), SHA256_RE, suite_name)
            if "files" in meta:
                for rel, digest in meta["files"].items():
                    self.assertFalse(rel.startswith("/"), rel)
                    self.assertNotIn("..", Path(rel).parts, rel)
                    self.assertRegex(str(digest), SHA256_RE, rel)
        for fname, doc in pin["rfc_documents"].items():
            self.assertTrue(str(doc["url"]).startswith("https://"), fname)
            self.assertRegex(str(doc["sha256"]), SHA256_RE, fname)

    def test_verify_wycheproof_happy_path_and_tamper_rejection(self):
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-test-") as td:
            root = Path(td)
            repo = root / "wp"
            repo.mkdir()
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "t@example.invalid",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "t@example.invalid",
            }
            subprocess.run(["git", "init", "-q", "-b", "main"], cwd=repo, check=True, env=env)
            lic = b"Apache License 2.0\n"
            vec = b'{"testGroups": []}\n'
            (repo / "LICENSE").write_bytes(lic)
            (repo / "testvectors_v1").mkdir()
            (repo / "testvectors_v1" / "demo.json").write_bytes(vec)
            subprocess.run(["git", "add", "."], cwd=repo, check=True, env=env)
            subprocess.run(["git", "commit", "-qm", "init"], cwd=repo, check=True, env=env)
            commit = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

            pin_file = root / "pin.json"
            pin_data = {
                "source_repo": "https://github.com/C2SP/wycheproof",
                "commit": commit,
                "license": "Apache-2.0",
                "license_file_sha256": hashlib.sha256(lic).hexdigest(),
                "data_only_fetch": True,
                "vector_files": {
                    "testvectors_v1/demo.json": {"sha256": hashlib.sha256(vec).hexdigest()},
                },
            }
            pin_file.write_text(json.dumps(pin_data), encoding="utf-8")
            self.assertEqual(fav.verify_wycheproof(pin_file, repo), 1)

            # Tampered vector file must fail closed.
            (repo / "testvectors_v1" / "demo.json").write_bytes(b'{"tampered": true}\n')
            with self.assertRaises(ValueError):
                fav.verify_wycheproof(pin_file, repo)

            # Symlinked vector file must fail closed.
            target = root / "outside.json"
            target.write_bytes(vec)
            (repo / "testvectors_v1" / "demo.json").unlink()
            (repo / "testvectors_v1" / "demo.json").symlink_to(target)
            with self.assertRaises(ValueError):
                fav.verify_wycheproof(pin_file, repo)

            # Path traversal in pin must fail closed.
            pin_data["vector_files"] = {"../outside.json": {"sha256": hashlib.sha256(vec).hexdigest()}}
            pin_file.write_text(json.dumps(pin_data), encoding="utf-8")
            with self.assertRaises(ValueError):
                fav.verify_wycheproof(pin_file, repo)

    def test_summarize_allowlist_and_unexpected_regression_gating(self):
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-sum-") as td:
            root = Path(td)
            allow = root / "known.json"
            allow.write_text(
                json.dumps({
                    "known_failures": [
                        {"suite": "chacha20_counter_test.json", "case_ids": ["40", "41"]},
                    ]
                }),
                encoding="utf-8",
            )
            # Only allowlisted failures -> strict exits 0.
            (root / "wycheproof_results.json").write_text(
                json.dumps([
                    {
                        "suite": "chacha20_counter_test.json",
                        "vectors_run": 42,
                        "failure_count": 2,
                        "failures": [{"suite": "chacha20_counter_test.json", "tcId": 40}, {"suite": "chacha20_counter_test.json", "tcId": 41}],
                    }
                ]),
                encoding="utf-8",
            )
            md, total_v, total_f, unexp_f = fav.summarize_results(root, allowlist_path=allow)
            self.assertEqual((total_v, total_f, unexp_f), (42, 2, 0))
            self.assertIn("chacha20_counter_test.json", md)
            self.assertEqual(
                fav.main(["summarize", "--results-dir", str(root), "--allowlist", str(allow), "--strict"]),
                0,
            )

            # Adding one unexpected regression -> strict exits 1.
            (root / "symmetric_results.json").write_text(
                json.dumps({
                    "runner": "SymmetricRunner.lean",
                    "suites": [{"suite": "fips180_4_sha2", "vectors_run": 10, "vectors_failed": 1}],
                    "failures": [{"suite": "fips180_4_sha2", "case_id": "SHA2_tc99"}],
                }),
                encoding="utf-8",
            )
            md2, total_v2, total_f2, unexp_f2 = fav.summarize_results(root, allowlist_path=allow)
            self.assertEqual((total_v2, total_f2, unexp_f2), (52, 3, 1))
            self.assertIn("SHA2_tc99", md2)
            self.assertEqual(
                fav.main(["summarize", "--results-dir", str(root), "--allowlist", str(allow), "--strict"]),
                1,
            )

    def test_workflow_references_existing_runners_and_pins(self):
        wf = (ROOT / ".github" / "workflows" / "crypto-vectors.yml").read_text(encoding="utf-8")
        for expected in (
            "scripts/crypto_vectors/fetch_and_verify.py",
            "scripts/crypto_vectors/wycheproof_pin.json",
            "scripts/crypto_vectors/acvp_rfc_pin.json",
            "scripts/crypto_vectors/known_failures.json",
            "scripts/crypto_vectors/extract_cobblestone.py",
            "scripts/crypto_vectors/gen_diff_fuzz.py",
            "scripts/crypto_vectors/extract_acvp_rfc.py",
            "scripts/crypto_vectors/Harness_Wycheproof.lean",
            "scripts/crypto_vectors/Harness_DiffFuzz.lean",
            "scripts/crypto_vectors/Harness_MLKEM.lean",
            "scripts/crypto_vectors/Harness_MLDSA.lean",
            "scripts/crypto_vectors/SymmetricRunner.lean",
            "scripts/crypto_vectors/ProtocolsRunner.lean",
        ):
            self.assertIn(expected, wf)
            self.assertTrue((ROOT / expected).is_file(), f"missing {expected}")


if __name__ == "__main__":
    unittest.main()
