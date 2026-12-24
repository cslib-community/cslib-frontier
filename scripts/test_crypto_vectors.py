# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for nightly crypto test-vector pin verification, summary gating, and workflow."""

from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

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
            "scripts/cache/get_mathlib.py --lean-action",
            "scripts/cache/get-missing.sh",
        ):
            self.assertIn(expected, wf)
            path_part = expected.split()[0]
            self.assertTrue((ROOT / path_part).is_file(), f"missing {path_part}")

    def test_wycheproof_pin_trailing_newline_and_no_dead_acvp_pins(self):
        self.assertTrue((CV_DIR / "wycheproof_pin.json").read_bytes().endswith(b"\n"))
        pin = json.loads((CV_DIR / "acvp_rfc_pin.json").read_text(encoding="utf-8"))
        self.assertEqual(set(pin["repositories"]), set(fav.GROUP_REPOS["all"]))
        acvp_suites = set(pin["repositories"]["usnistgov/ACVP-Server"]["suites"])
        self.assertEqual(acvp_suites, set(fav.ACVP_SYMMETRIC_SUITES))
        expected_rfcs = set(fav.GROUP_RFCS["symmetric"]) | set(fav.GROUP_RFCS["protocols"])
        self.assertEqual(set(pin["rfc_documents"]), expected_rfcs)
        forbidden_suffixes = (".go", ".py", ".rs", ".patch", "go.mod", "go.sum", "Cargo.toml", "Cargo.lock")
        for repo_key, meta in pin["repositories"].items():
            for rel in meta.get("files", {}):
                self.assertFalse(rel.endswith(forbidden_suffixes), f"non-data pin {repo_key}:{rel}")

    def test_rfc_download_rejects_path_traversal_on_fresh_dir(self):
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-rfc-") as td:
            root = Path(td)
            rfc_root = root / "fresh_rfc_root"
            self.assertFalse((rfc_root / "rfcs").exists())
            pin_file = root / "pin.json"
            bad_pin = {
                "repositories": {},
                "rfc_documents": {
                    "../escape.txt": {
                        "url": "https://www.rfc-editor.org/rfc/rfc5869.txt",
                        "sha256": "0" * 64,
                    },
                },
            }
            pin_file.write_text(json.dumps(bad_pin), encoding="utf-8")
            with mock.patch.dict(fav.GROUP_REPOS, {"all": frozenset()}):
                with mock.patch.object(fav, "_download_pinned_file") as dl_mock:
                    with self.assertRaises(ValueError):
                        fav.fetch_and_verify_acvp_rfc(
                            pin_file, root / "acvp", rfc_root, group="all", verify_only=False
                        )
                    dl_mock.assert_not_called()

            # Absolute path must also fail closed on a fresh directory.
            rfc_root2 = root / "fresh_rfc_root2"
            bad_pin["rfc_documents"] = {
                "/etc/passwd": {
                    "url": "https://www.rfc-editor.org/rfc/rfc5869.txt",
                    "sha256": "0" * 64,
                },
            }
            pin_file.write_text(json.dumps(bad_pin), encoding="utf-8")
            with mock.patch.dict(fav.GROUP_REPOS, {"all": frozenset()}):
                with mock.patch.object(fav, "_download_pinned_file") as dl_mock:
                    with self.assertRaises(ValueError):
                        fav.fetch_and_verify_acvp_rfc(
                            pin_file, root / "acvp", rfc_root2, group="all", verify_only=False
                        )
                    dl_mock.assert_not_called()

    def test_sparse_anchoring_and_wider_rerun_materializes_files(self):
        self.assertEqual(
            fav.anchor_sparse_patterns(["LICENSE", "test-vectors/a.json"]),
            ["/LICENSE", "/test-vectors/a.json"],
        )
        for bad in ("/abs.json", "../up.json", "sub/../up.json", r"a\b.json", ""):
            with self.assertRaises(ValueError):
                fav.anchor_sparse_patterns([bad])

        with tempfile.TemporaryDirectory(prefix="crypto-vectors-sparse-") as td:
            root = Path(td)
            repo = root / "repo"
            repo.mkdir()
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "t@example.invalid",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "t@example.invalid",
            }
            subprocess.run(["git", "init", "-q", "-b", "main"], cwd=repo, check=True, env=env)
            (repo / "LICENSE").write_text("root license\n", encoding="utf-8")
            (repo / "nested").mkdir()
            (repo / "nested" / "LICENSE").write_text("nested license\n", encoding="utf-8")
            (repo / "a.json").write_text("{}\n", encoding="utf-8")
            (repo / "b.json").write_text("{}\n", encoding="utf-8")
            subprocess.run(["git", "add", "."], cwd=repo, check=True, env=env)
            subprocess.run(["git", "commit", "-qm", "init"], cwd=repo, check=True, env=env)
            commit = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

            # Simulate an existing narrow sparse checkout, then re-run with wider sparse_paths.
            subprocess.run(["git", "-C", str(repo), "sparse-checkout", "init", "--no-cone"], check=True)
            subprocess.run(
                ["git", "-C", str(repo), "sparse-checkout", "set", "--no-cone", "--", "/LICENSE", "/a.json"],
                check=True,
            )
            self.assertTrue((repo / "LICENSE").is_file())
            self.assertFalse((repo / "nested" / "LICENSE").exists())
            self.assertFalse((repo / "b.json").exists())

            fav._clone_pinned_data_only(
                "https://example.invalid/repo.git",
                commit,
                repo,
                sparse_paths=["LICENSE", "b.json"],
            )
            self.assertTrue((repo / "LICENSE").is_file())
            self.assertTrue((repo / "a.json").is_file())
            self.assertTrue((repo / "b.json").is_file())
            self.assertFalse((repo / "nested" / "LICENSE").exists())

    def test_summarize_strict_fail_closed_and_missing_allowlist(self):
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-strict-") as td:
            root = Path(td)
            # 1. Zero *_results.json files -> strict must fail closed.
            self.assertEqual(fav.main(["summarize", "--results-dir", str(root), "--strict"]), 1)

            # 2. Missing allowlist path -> must raise FileNotFoundError.
            with self.assertRaises(FileNotFoundError):
                fav.summarize_results(root, allowlist_path=root / "does_not_exist.json")

            # 3. Report with zero vectors executed -> strict must fail closed.
            (root / "empty_results.json").write_text(
                json.dumps({"suites": [{"suite": "demo", "vectors_run": 0, "vectors_failed": 0}], "failures": []}),
                encoding="utf-8",
            )
            self.assertEqual(fav.main(["summarize", "--results-dir", str(root), "--strict"]), 1)

            # 4. Top-level failure whose suite is absent from `suites` must NOT be dropped.
            (root / "empty_results.json").write_text(
                json.dumps({
                    "suites": [{"suite": "known_suite", "vectors_run": 10, "vectors_failed": 0}],
                    "failures": [{"suite": "orphan_suite", "case_id": "bad_row_1"}],
                }),
                encoding="utf-8",
            )
            md, total_v, total_f, unexp_f = fav.summarize_results(root)
            self.assertEqual((total_v, total_f, unexp_f), (10, 1, 1))
            self.assertIn("orphan_suite", md)
            self.assertIn("bad_row_1", md)
            self.assertEqual(fav.main(["summarize", "--results-dir", str(root), "--strict"]), 1)

    def test_gen_diff_fuzz_pbkdf2_dklen0_boundary(self):
        src = (CV_DIR / "gen_diff_fuzz.py").read_text(encoding="utf-8")
        self.assertIn("valid = c > 0 and dl > 0", src)
        self.assertIn('"valid": valid', src)
        if importlib.util.find_spec("cryptography") is not None:
            with tempfile.TemporaryDirectory(prefix="crypto-vectors-df-") as td:
                out_json = Path(td) / "diff_fuzz.json"
                subprocess.run([sys.executable, "-B", str(CV_DIR / "gen_diff_fuzz.py"), str(out_json)], check=True)
                data = json.loads(out_json.read_text(encoding="utf-8"))
                dk0 = [v for v in data["pbkdf2_hmacsha256"] if v["dkLen"] == 0]
                self.assertEqual(len(dk0), 1)
                self.assertIs(dk0[0]["valid"], False)
                self.assertEqual(dk0[0]["dk"], "")
                for v in data["pbkdf2_hmacsha256"]:
                    if v["dkLen"] > 0 and v["c"] > 0:
                        self.assertIs(v["valid"], True)
                for v in data["scrypt"]:
                    self.assertIs(v["valid"], True)

    def test_extract_acvp_rfc_boundaries_and_no_uncalled_pqc(self):
        src = (CV_DIR / "extract_acvp_rfc.py").read_text(encoding="utf-8")
        self.assertNotIn("def extract_pqc", src)
        self.assertNotIn("NTT wire failure", src)
        self.assertIn('"PBKDF2_dkLen0_boundary", b"passwd".hex(), b"salt".hex(), "1", "0", "none"', src)
        self.assertIn('"PBKDF2_c0_boundary", b"passwd".hex(), b"salt".hex(), "0", "32", "none"', src)
        self.assertIn("Scrypt_Invalid_N_ge_2pow16r", src)
        self.assertIn("Scrypt_Invalid_p128r_overflow", src)

    def test_workflow_hardening_choice_cache_and_lake_build_targets(self):
        wf = (ROOT / ".github" / "workflows" / "crypto-vectors.yml").read_text(encoding="utf-8")
        # Blocker 1: valid cache scripts only (no nonexistent restore_project.sh or ensure.sh).
        self.assertNotIn("restore_project.sh", wf)
        self.assertNotIn("scripts/cache/ensure.sh", wf)
        self.assertIn("python3 -B scripts/cache/get_mathlib.py --lean-action", wf)
        self.assertIn("scripts/cache/get-missing.sh", wf)
        # Blocker 2: explicit if ! guard for python3-cryptography install.
        self.assertIn('if ! python3 -B -c "import cryptography" 2>/dev/null; then', wf)
        # Blocker 4: choice input + fail-fast validation on unrecognized suite.
        self.assertIn("type: choice", wf)
        for opt in ("all", "wycheproof", "diff-fuzz", "acvp-symmetric", "rfc-protocols"):
            self.assertIn(f"- {opt}", wf)
        self.assertIn("unrecognized suite input", wf)

        # Every CslibFrontier.Crypto.* import of every runner must be built in its matrix leg.
        leg_runners = {
            "wycheproof": ["Harness_Wycheproof.lean", "Harness_MLKEM.lean", "Harness_MLDSA.lean"],
            "diff-fuzz": ["Harness_DiffFuzz.lean"],
            "acvp-symmetric": ["SymmetricRunner.lean"],
            "rfc-protocols": ["ProtocolsRunner.lean"],
        }
        import_re = re.compile(r"^import\s+(CslibFrontier\.Crypto\.[A-Za-z0-9_.]+)\s*$", re.M)
        for leg, runners in leg_runners.items():
            m = re.search(rf"^\s*{re.escape(leg)}\)\n(.*?)^\s*;;", wf, re.M | re.S)
            self.assertIsNotNone(m, f"missing lake build case arm for {leg}")
            arm_mods = set(re.findall(r"CslibFrontier\.Crypto\.[A-Za-z0-9_.]+", m.group(1)))
            needed: set[str] = set()
            for rname in runners:
                rsrc = (CV_DIR / rname).read_text(encoding="utf-8")
                needed.update(import_re.findall(rsrc))
            self.assertEqual(arm_mods, needed, f"lake build target mismatch for {leg}")
            for mod in arm_mods:
                rel_lean = Path(*mod.split(".")).with_suffix(".lean")
                self.assertTrue((ROOT / rel_lean).is_file(), f"built target missing source: {rel_lean}")

    def test_lean_runners_fail_closed_and_line_lengths(self):
        for fname in ("SymmetricRunner.lean", "ProtocolsRunner.lean"):
            src = (CV_DIR / fname).read_text(encoding="utf-8")
            self.assertNotIn("| _ => .ok", src, f"fail-open row parser in {fname}")
        sym_src = (CV_DIR / "SymmetricRunner.lean").read_text(encoding="utf-8")
        self.assertIn("decide (ValidScryptParams n r p dk)", sym_src)
        for lean_path in sorted(CV_DIR.glob("*.lean")):
            for lineno, line in enumerate(lean_path.read_text(encoding="utf-8").splitlines(), 1):
                self.assertLessEqual(
                    len(line), 100, f"{lean_path.name}:{lineno} exceeds 100 cols ({len(line)})"
                )


if __name__ == "__main__":
    unittest.main()
