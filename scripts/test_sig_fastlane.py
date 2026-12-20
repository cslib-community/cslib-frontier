#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit, workflow-wiring, and real Lean 4 tests for `scripts/ci/sig_fastlane.py` & `FastlaneAudit.lean`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts" / "ci"))

import sig_fastlane as sf  # noqa: E402
import test_full_check as tfc  # noqa: E402


def _git(cwd: Path, *args: str) -> str:
    return subprocess.run(
        ["git", *args],
        cwd=cwd,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()


def _init_repo(repo: Path) -> None:
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")


def _clean_env(overrides: dict[str, str]) -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GITHUB_")}
    env.update(overrides)
    return env


def _sample_snapshot(axioms: list[str] | None = None) -> dict:
    snap = sf.csu.Snapshot(
        modules=("CslibFrontier.Demo.A",),
        declarations=(
            sf.csu.DeclSig(
                module="CslibFrontier.Demo.A",
                name="Cslib.Demo.add_zero_right",
                kind="thm",
                exported_kind="axiom",
                reducibility="",
                level_params=(),
                level_count=0,
                type_pp="∀ n : Nat, n + 0 = n",
                kernel_type="forall n : Nat, Eq Nat (Nat.add n 0) n",
                exposed_body_hash="",
                axioms=tuple(sorted(axioms or ())),
            ),
        ),
    )
    return snap.to_dict()


def _write_fake_split_artifacts(
    lib_dir: Path,
    mod: str,
    *,
    olean: bytes = b"fake-olean-v1",
    priv: bytes = b"fake-priv-v1",
    ir: bytes | None = b"fake-ir-v1",
    ir_sig: bytes | None = b"fake-irsig-v1",
) -> None:
    base = lib_dir / Path(*mod.split("."))
    base.parent.mkdir(parents=True, exist_ok=True)
    Path(f"{base}.olean").write_bytes(olean)
    Path(f"{base}.olean.private").write_bytes(priv)
    if ir is not None:
        Path(f"{base}.ir").write_bytes(ir)
    if ir_sig is not None:
        Path(f"{base}.ir.sig").write_bytes(ir_sig)


class PurePythonFastLaneTests(unittest.TestCase):
    """Pure-Python tests that run in `source-checks` without requiring a Lean installation."""

    def test_discover_eligible_files_rejects_added_deleted_and_outside_paths(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            (repo / "CslibFrontier/Demo/A.lean").write_text("module\npublic theorem a : True := trivial\n")
            (repo / "CslibFrontier/Demo/Del.lean").write_text("module\npublic theorem d : True := trivial\n")
            (repo / "README.md").write_text("hi\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base")
            base = _git(repo, "rev-parse", "HEAD")

            # Modified library file -> eligible
            (repo / "CslibFrontier/Demo/A.lean").write_text("module\npublic theorem a : True := by trivial\n")
            _git(repo, "commit", "-am", "proof edit")
            rels, mods, err = sf.discover_eligible_files(repo, base)
            self.assertIsNone(err)
            self.assertEqual(rels, ["CslibFrontier/Demo/A.lean"])
            self.assertEqual(mods, ["CslibFrontier.Demo.A"])

            # Added file -> rejected
            (repo / "CslibFrontier/Demo/B.lean").write_text("module\npublic theorem b : True := trivial\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add B")
            _, _, err2 = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err2)
            self.assertIn("non-modification", err2)

            # Deleted file -> rejected
            _git(repo, "reset", "--hard", base)
            _git(repo, "rm", "CslibFrontier/Demo/Del.lean")
            _git(repo, "commit", "-m", "delete Del")
            _, _, err_del = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err_del)
            self.assertIn("non-modification", err_del)

            # Edit outside CslibFrontier/ -> rejected
            _git(repo, "reset", "--hard", base)
            (repo / "README.md").write_text("updated\n")
            _git(repo, "commit", "-am", "doc edit")
            _, _, err3 = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err3)
            self.assertIn("outside CslibFrontier", err3)

    def test_find_import_all_clients_covers_all_scan_roots_and_valid_forms(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            for d in ("CslibFrontier/Demo", "CslibFrontierTests/Demo", "scripts", "tools"):
                (repo / d).mkdir(parents=True)
            (repo / "CslibFrontier/Demo/A.lean").write_text("module\n")
            (repo / "CslibFrontier/Demo/CommentAndStr.lean").write_text(
                'module\n-- import all CslibFrontier.Demo.A\n'
                'def s := "import all CslibFrontier.Demo.A"\n'
            )
            (repo / "CslibFrontierTests/Demo/Plain.lean").write_text(
                "module\nimport all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/LineCommentSplit.lean").write_text(
                "module\nimport -- private helpers\n  all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/SameLineModule.lean").write_text(
                "module import all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/ChainedImport.lean").write_text(
                "module\nimport Init import all CslibFrontier.Demo.A\n"
            )
            (repo / "scripts/CliClient.lean").write_text(
                "module\nimport all CslibFrontier.Demo.A\n"
            )
            (repo / "tools/ToolClient.lean").write_text(
                "module\nimport all CslibFrontier.Demo.A\n"
            )
            hits, err = sf.find_import_all_clients(repo, ["CslibFrontier.Demo.A"])
            self.assertIsNone(err)
            self.assertEqual(
                hits,
                [
                    ("CslibFrontierTests/Demo/ChainedImport.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/LineCommentSplit.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/Plain.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/SameLineModule.lean", "CslibFrontier.Demo.A"),
                    ("scripts/CliClient.lean", "CslibFrontier.Demo.A"),
                    ("tools/ToolClient.lean", "CslibFrontier.Demo.A"),
                ],
            )

    def test_artifact_snapshot_and_verification_detects_any_exported_delta(self):
        with tempfile.TemporaryDirectory() as td:
            lib = Path(td)
            mod = "CslibFrontier.Demo.A"
            # Missing .olean.private (classic non-module build) -> rejected.
            (lib / "CslibFrontier/Demo").mkdir(parents=True)
            (lib / "CslibFrontier/Demo/A.olean").write_bytes(b"classic")
            _, err_classic = sf.snapshot_base_artifacts(lib, [mod])
            self.assertIsNotNone(err_classic)
            self.assertIn(".olean.private", err_classic)

            # Split module build -> snapshotted cleanly; private-only delta stays valid.
            _write_fake_split_artifacts(lib, mod)
            recs, err = sf.snapshot_base_artifacts(lib, [mod])
            self.assertIsNone(err)
            payload = {"schema": 1, "modules": recs}
            (lib / "CslibFrontier/Demo/A.olean.private").write_bytes(b"different-private-proof")
            self.assertIsNone(sf.verify_exported_artifacts(lib, [mod], payload))

            # Any change to .olean -> rejected.
            (lib / "CslibFrontier/Demo/A.olean").write_bytes(b"mutated-olean")
            err_o = sf.verify_exported_artifacts(lib, [mod], payload)
            self.assertIsNotNone(err_o)
            self.assertIn("exported .olean changed", err_o)

            # Restore .olean; mutate .ir -> rejected.
            (lib / "CslibFrontier/Demo/A.olean").write_bytes(b"fake-olean-v1")
            (lib / "CslibFrontier/Demo/A.ir").write_bytes(b"mutated-ir")
            err_ir = sf.verify_exported_artifacts(lib, [mod], payload)
            self.assertIsNotNone(err_ir)
            self.assertIn("compiled .ir changed", err_ir)

            # Restore .ir; mutate .ir.sig -> rejected.
            (lib / "CslibFrontier/Demo/A.ir").write_bytes(b"fake-ir-v1")
            (lib / "CslibFrontier/Demo/A.ir.sig").write_bytes(b"mutated-irsig")
            err_irs = sf.verify_exported_artifacts(lib, [mod], payload)
            self.assertIsNotNone(err_irs)
            self.assertIn("compiled .ir.sig changed", err_irs)

    def test_prepare_fails_closed_exit_0_on_dirty_tree_or_missing_artifacts(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            a = repo / "CslibFrontier/Demo/A.lean"
            a.write_text("module\npublic theorem a : True := trivial\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base")
            base = _git(repo, "rev-parse", "HEAD")

            # Missing base .olean -> eligible=false, exit 0
            a.write_text("module\npublic theorem a : True := by trivial\n")
            _git(repo, "commit", "-am", "clean proof")
            gh_out = repo / "prep.out"
            rc = sf.main([
                "prepare",
                "--root", str(repo),
                "--base", base,
                "--snapshot-out", str(repo / "snap.json"),
                "--modules-file", str(repo / "mods.txt"),
                "--github-output", str(gh_out),
            ])
            self.assertEqual(rc, 0)
            self.assertIn("eligible=false", gh_out.read_text())

            # Dirty working tree -> eligible=false, exit 0
            a.write_text("module\npublic theorem a : True := sorry\n")
            gh_out2 = repo / "prep2.out"
            rc2 = sf.main([
                "prepare",
                "--root", str(repo),
                "--base", base,
                "--snapshot-out", str(repo / "snap.json"),
                "--modules-file", str(repo / "mods.txt"),
                "--github-output", str(gh_out2),
            ])
            self.assertEqual(rc2, 0)
            txt2 = gh_out2.read_text()
            self.assertIn("eligible=false", txt2)
            self.assertIn("uncommitted", txt2)

    def test_certify_checks_artifacts_exact_axioms_private_axioms_and_oserror(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lib = root / ".lake/build/lib/lean"
            mod = "CslibFrontier.Demo.A"
            _write_fake_split_artifacts(lib, mod)
            recs, err = sf.snapshot_base_artifacts(lib, [mod])
            self.assertIsNone(err)

            snap = root / "before.json"
            snap.write_text(
                json.dumps(_sample_snapshot(["Classical.choice", "propext", "Quot.sound"])),
                encoding="utf-8",
            )
            art = snap.with_suffix(".artifacts.json")
            art.write_text(json.dumps({"schema": 1, "modules": recs}), encoding="utf-8")
            mods_file = root / "mods.txt"
            mods_file.write_text(f"{mod}\n", encoding="utf-8")

            def _make_runner(after_payload: dict, ax_payload: dict):
                def _runner(cmd, **_kwargs):
                    if "--snapshot-out" in cmd:
                        out_path = Path(cmd[cmd.index("--snapshot-out") + 1])
                        out_path.write_text(json.dumps(after_payload), encoding="utf-8")
                        return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="", stderr="")
                    if "audit-axioms" in cmd:
                        return subprocess.CompletedProcess(
                            args=cmd, returncode=0, stdout=json.dumps(ax_payload) + "\n", stderr=""
                        )
                    raise AssertionError(f"unexpected subprocess cmd: {cmd}")
                return _runner

            # 1. All 3 gates pass -> certified=true + attestation written.
            gh_out = root / "gh_out.txt"
            summary = root / "notices.md"
            step_sum = root / "step.md"
            with mock.patch.object(
                sf.subprocess,
                "run",
                side_effect=_make_runner(
                    _sample_snapshot(["Classical.choice", "propext", "Quot.sound"]),
                    {"ok": True, "modules": 1, "constantsChecked": 7, "reason": "", "issues": []},
                ),
            ):
                rc = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--summary-file", str(summary),
                    "--step-summary", str(step_sum),
                    "--github-output", str(gh_out),
                ])
            self.assertEqual(rc, 0)
            self.assertIn("certified=true", gh_out.read_text())
            self.assertIn("Signature-Lock Attestation", summary.read_text())
            self.assertIn("**7** full-module constant(s)", summary.read_text())
            self.assertIn(f"`{mod}`", step_sum.read_text())

            # 2. Axiom reduction (with identical fake .olean) -> rejected by Gate 2 exact-axiom check.
            gh_out2 = root / "gh_out2.txt"
            with mock.patch.object(
                sf.subprocess,
                "run",
                side_effect=_make_runner(
                    _sample_snapshot([]),
                    {"ok": True, "modules": 1, "constantsChecked": 7, "reason": "", "issues": []},
                ),
            ):
                rc2 = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--github-output", str(gh_out2),
                ])
            self.assertEqual(rc2, 0)
            txt2 = gh_out2.read_text()
            self.assertIn("certified=false", txt2)
            self.assertIn("exact axiom set changed", txt2)

            # 3. Private non-standard axiom -> rejected by Gate 3 whole-module axiom audit.
            gh_out3 = root / "gh_out3.txt"
            with mock.patch.object(
                sf.subprocess,
                "run",
                side_effect=_make_runner(
                    _sample_snapshot(["Classical.choice", "propext", "Quot.sound"]),
                    {
                        "ok": False,
                        "modules": 1,
                        "constantsChecked": 7,
                        "reason": "1 non-standard axiom issue(s)",
                        "issues": [{"module": mod, "name": "_private.hidden", "axioms": ["sorryAx"]}],
                    },
                ),
            ):
                rc3 = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--github-output", str(gh_out3),
                ])
            self.assertEqual(rc3, 0)
            txt3 = gh_out3.read_text()
            self.assertIn("certified=false", txt3)
            self.assertIn("whole-module private axiom audit failed", txt3)

            # 4. OSError launching subprocess -> fails closed with exit 0.
            gh_out4 = root / "gh_out4.txt"
            with mock.patch.object(sf.subprocess, "run", side_effect=OSError("spawn failed")):
                rc4 = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--github-output", str(gh_out4),
                ])
            self.assertEqual(rc4, 0)
            self.assertIn("certified=false", gh_out4.read_text())

    def test_lint_subcommand_delegates_to_quick_check_run_lint(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mods_file = root / "mods.txt"
            mods_file.write_text("CslibFrontier.Demo.A\nCslibFrontier.Demo.B\n", encoding="utf-8")
            with mock.patch.object(sf.quick_check, "run_lint", return_value=0) as mock_lint:
                rc = sf.main(["lint", "--root", str(root), "--modules-file", str(mods_file)])
            self.assertEqual(rc, 0)
            mock_lint.assert_called_once()
            passed_root, plan = mock_lint.call_args.args
            self.assertEqual(passed_root, root.resolve())
            self.assertEqual(plan.targets, ["CslibFrontier.Demo.A", "CslibFrontier.Demo.B"])
            self.assertEqual(
                plan.lint,
                {
                    "CslibFrontier.Demo.A": ["CslibFrontier.Demo.A"],
                    "CslibFrontier.Demo.B": ["CslibFrontier.Demo.B"],
                },
            )

    def test_helper_exes_match_declared_lakefile_targets(self):
        cfg = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        declared_exes = {
            exe["name"]
            for exe in cfg.get("lean_exe", [])
            if isinstance(exe, dict) and isinstance(exe.get("name"), str)
        }
        self.assertTrue(set(sf.HELPER_EXES).issubset(declared_exes), declared_exes)

    def test_workflow_wires_fastlane_fail_closed_only_on_pr(self):
        wf = (ROOT / ".github/workflows/lean_action_ci.yml").read_text(encoding="utf-8")
        self.assertIn("id: sig-fastlane-prep", wf)
        self.assertIn("id: build-fastlane", wf)
        self.assertIn("id: sig-fastlane-certify", wf)
        self.assertIn("steps.pr-handoff.outputs.restored == 'true'", wf)
        self.assertIn("vars.DISABLE_SIG_FASTLANE", wf)
        self.assertIn("vars.FORCE_FULL_CI", wf)
        self.assertIn("steps.sig-fastlane-certify.outputs.certified != 'true'", wf)
        self.assertIn("scripts/test_sig_fastlane.py", wf)


@unittest.skipUnless(
    shutil.which("lake") and shutil.which("lean"),
    "requires Lean 4 / Lake installation",
)
class RealLeanFastLaneTests(unittest.TestCase):
    """End-to-end Lean 4.37.0 tests covering Lean-native AST allowlist, artifact identity, and axioms."""

    def _setup_lake_repo(self, repo: Path) -> None:
        _init_repo(repo)
        (repo / "lean-toolchain").write_text(
            (ROOT / "lean-toolchain").read_text(encoding="utf-8"),
            encoding="utf-8",
        )
        (repo / "lakefile.toml").write_text(
            'name = "demo"\n'
            'defaultTargets = ["CslibFrontier"]\n'
            '[[lean_lib]]\n'
            'name = "CslibFrontier"\n'
            'roots = []\n'
            'globs = ["CslibFrontier.+"]\n',
            encoding="utf-8",
        )
        (repo / "scripts").mkdir()
        for rel in (
            "scripts/FastlaneAudit.lean",
            "scripts/SigSnapshot.lean",
            "scripts/check_sig_unchanged.py",
            "scripts/lean_outputs.py",
            "scripts/lean_source.py",
        ):
            shutil.copy2(ROOT / rel, repo / rel)

    def test_end_to_end_proof_refactor_exact_axioms_private_axioms_and_import_all_gate(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._setup_lake_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            syn = repo / "CslibFrontier/Demo/Syn.lean"
            hub = repo / "CslibFrontier/Demo/Hub.lean"
            client = repo / "CslibFrontier/Demo/Client.lean"

            syn.write_text(
                "module\n"
                "public section\n"
                'syntax:max atomic("|" noWs) term:max : term\n'
                "macro_rules | `(|$x) => `($x)\n"
                "end\n",
                encoding="utf-8",
            )
            base_hub = (
                "module\n"
                "public import CslibFrontier.Demo.Syn\n"
                "meta import Lean\n"
                "public def f (n : Nat) : Nat := n + 0\n"
                "public def g (n : Nat) : Nat := n\n"
                "public theorem f_to_g (n : Nat) : f n = g n := by\n"
                "  unfold f g; exact Nat.add_zero n\n"
                "public theorem add_zero_right (n : Nat) :\n"
                "    |n = n → ∀ (a : Nat), match a with | 0 => n + 0 = n | _ => n + 0 = n := by\n"
                "  intro _ a; cases a <;> exact Nat.add_zero n\n"
                "public theorem classical_zero (n : Nat) : n + 0 = n := by\n"
                "  cases Classical.em (n = 0) <;> exact Nat.add_zero n\n"
                "set_option Elab.async false in\n"
                "public theorem sync_thm (n : Nat) : n + 0 = n := by\n"
                "  exact Nat.add_zero n\n"
            )
            hub.write_text(base_hub, encoding="utf-8")
            client.write_text(
                "module\n"
                "public import CslibFrontier.Demo.Hub\n"
                "public theorem client_use (n : Nat) (h : f n = 7) : f (n + 0) = 7 := by\n"
                "  have _ := add_zero_right n rfl (a := 0)\n"
                "  simp; exact h\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base")
            base = _git(repo, "rev-parse", "HEAD")

            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            client_olean = repo / ".lake/build/lib/lean/CslibFrontier/Demo/Client.olean"
            client_mtime_before = client_olean.stat().st_mtime_ns

            # 1. Valid proof-body refactor adding a private helper + `where` clause -> certified=true,
            #    `has_private_changes=true`, and `Client.olean` is NOT rebuilt.
            hub.write_text(
                base_hub.replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    "intro _ a; cases a <;> exact helper_zero n\nwhere\n  helper_zero (m : Nat) : m + 0 = m := Nat.add_zero m",
                ) + "\nprivate theorem extra_priv : True := trivial\n",
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "refactor proof with private helper")

            snap = repo / "sig-before.json"
            mods_file = repo / "sig-modules.txt"
            prep_out = repo / "prep.out"
            cert_out = repo / "cert.out"
            notices = repo / "notices.md"

            self.assertEqual(sf.main([
                "prepare", "--root", str(repo), "--base", base,
                "--snapshot-out", str(snap), "--modules-file", str(mods_file),
                "--github-output", str(prep_out),
            ]), 0)
            prep_txt = prep_out.read_text()
            self.assertIn("eligible=true", prep_txt)
            self.assertIn("has_private_changes=true", prep_txt)

            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            self.assertEqual(client_olean.stat().st_mtime_ns, client_mtime_before)

            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(snap),
                "--modules-file", str(mods_file), "--summary-file", str(notices),
                "--github-output", str(cert_out),
            ]), 0)
            self.assertIn("certified=true", cert_out.read_text())
            self.assertIn("Signature-Lock Attestation", notices.read_text())

            # 2. Attack 1c (rev-delta-19183-r3): hidden `native_decide` inside `s!"{...}"` in an
            #    unreachable `private theorem` (and hidden `sorry`). Even though exported `.olean`
            #    stays bit-identical and `build` succeeds with rc=0, `certify` Gate 3 rejects it!
            hub.write_text(
                base_hub
                + '\nprivate theorem hidden_native : True := by\n'
                + '  have _ : String := s!"{(let _ : 1 + 1 = 2 := (by native_decide); (0 : Nat))}"\n'
                + '  trivial\n',
                encoding="utf-8",
            )
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            cert_native = repo / "cert_native.out"
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(snap),
                "--modules-file", str(mods_file), "--github-output", str(cert_native),
            ]), 0)
            txt_native = cert_native.read_text()
            self.assertIn("certified=false", txt_native)
            self.assertIn("whole-module private axiom audit failed", txt_native)

            # 3. Bonus kernel attack: `run_tac addSimpTheorem` inside an existing
            #    `set_option Elab.async false in` theorem. Even though `build` succeeds with rc=0,
            #    `certify` Gate 1 rejects it immediately because exported `.olean` bytes changed!
            hub.write_text(
                base_hub.replace(
                    "public theorem sync_thm (n : Nat) : n + 0 = n := by\n  exact Nat.add_zero n",
                    "public theorem sync_thm (n : Nat) : n + 0 = n := by\n"
                    "  run_tac Lean.Meta.addSimpTheorem Lean.Meta.simpExtension `f_to_g true false .global 10000\n"
                    "  exact Nat.add_zero n",
                ),
                encoding="utf-8",
            )
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            cert_runtac = repo / "cert_runtac.out"
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(snap),
                "--modules-file", str(mods_file), "--github-output", str(cert_runtac),
            ]), 0)
            txt_runtac = cert_runtac.read_text()
            self.assertIn("certified=false", txt_runtac)
            self.assertIn("exported .olean changed", txt_runtac)

            # 4. Axiom expansion & axiom reduction -> rejected by `certify` (both `.olean`
            #    `exportedAxiomsExt` and exact axiom check).
            hub.write_text(
                base_hub.replace(
                    "cases Classical.em (n = 0) <;> exact Nat.add_zero n",
                    "exact Nat.add_zero n",
                ),
                encoding="utf-8",
            )
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            cert_shrink = repo / "cert_shrink.out"
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(snap),
                "--modules-file", str(mods_file), "--github-output", str(cert_shrink),
            ]), 0)
            self.assertIn("certified=false", cert_shrink.read_text())

            # 5. All 7 source-level bypass attacks from rev-delta-19183-r3 rejected!
            #    Restore base .olean first so base artifacts are clean.
            hub.write_text(base_hub, encoding="utf-8")
            subprocess.run(["lake", "build", "CslibFrontier.Demo.Hub"], cwd=repo, check=True, capture_output=True)

            source_attacks = {
                "1a_guillemet_comment": base_hub.replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    "have «/-» : True := trivial\n  intro _ a; cases a <;> exact Nat.add_zero n\n"
                    "attribute [simp high] f_to_g\nprivate theorem «-/» : True := trivial",
                ),
                "1a_guillemet_quote": base_hub.replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    'have «"» : True := trivial\n  intro _ a; cases a <;> exact Nat.add_zero n\n'
                    'attribute [simp high] f_to_g\nprivate theorem «"» : True := trivial',
                ),
                "1b_interp_quote_parity": base_hub.replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    'have _ : String := s!"{\'"\'}"\n  intro _ a; cases a <;> exact Nat.add_zero n\n'
                    'attribute [simp high] f_to_g\nprivate theorem _close : True := by\n'
                    '  have _ : Char := \'"\'\n  trivial',
                ),
                "2a_indented_deprecated_module": (
                    base_hub + '  deprecated_module "moved" (since := "2026-12-20")\n'
                ),
                "2b_indented_run_elab": (
                    base_hub
                    + "  run_elab Lean.Meta.addSimpTheorem Lean.Meta.simpExtension `f_to_g true false .global 10000\n"
                ),
                "3_pipe_before_match_binder_rename": base_hub.replace(
                    "∀ (a : Nat), match a", "∀ (b : Nat), match b"
                ).replace("intro _ a; cases a", "intro _ b; cases b"),
                "where_attribute_smuggle": base_hub.replace(
                    "exact Nat.add_zero n",
                    "exact aux n\nwhere\n  @[simp] aux (m : Nat) : m + 0 = m := Nat.add_zero m",
                    1,
                ),
            }
            # Batch-verify every attack in a single FastlaneAudit.lean invocation for speed,
            # plus verify the full `prepare` CLI path end-to-end on `1a_guillemet_comment`.
            lib_dir = repo / ".lake/build/lib/lean"
            spec = []
            for tag, mutated in source_attacks.items():
                bf = repo / f"atk_{tag}_base.lean"
                hf = repo / f"atk_{tag}_head.lean"
                bf.write_text(base_hub, encoding="utf-8")
                hf.write_text(mutated, encoding="utf-8")
                spec.append({"module": f"CslibFrontier.Demo.Atk_{tag}", "baseFile": str(bf), "headFile": str(hf)})
            spec_path = repo / "atk_spec.json"
            spec_path.write_text(json.dumps(spec), encoding="utf-8")
            atk_proc = subprocess.run(
                ["lake", "env", "lean", "--run", str(repo / "scripts/FastlaneAudit.lean"),
                 "audit-source", "--lib-dir", str(lib_dir), str(spec_path)],
                cwd=repo, capture_output=True, text=True,
            )
            self.assertEqual(
                atk_proc.returncode, 0, f"stdout={atk_proc.stdout}\nstderr={atk_proc.stderr}"
            )
            atk_payload = json.loads(atk_proc.stdout.strip().splitlines()[-1])
            self.assertFalse(atk_payload["ok"])
            self.assertEqual(len(atk_payload["results"]), len(source_attacks))
            for tag, item in zip(source_attacks.keys(), atk_payload["results"]):
                self.assertFalse(item["ok"], f"attack {tag} bypassed FastlaneAudit audit-source!")

            _git(repo, "reset", "--hard", base)
            hub.write_text(source_attacks["1a_guillemet_comment"], encoding="utf-8")
            _git(repo, "commit", "-am", "attack 1a end-to-end prepare")
            pout = repo / "prep_1a.out"
            rc = sf.main([
                "prepare", "--root", str(repo), "--base", base,
                "--snapshot-out", str(repo / "snap_1a.json"),
                "--modules-file", str(repo / "mods_1a.txt"),
                "--github-output", str(pout),
            ])
            self.assertEqual(rc, 0)
            self.assertIn("eligible=false", pout.read_text())

            # 6. Downstream `import all` client -> rejected at `prepare`.
            _git(repo, "reset", "--hard", base)
            client.write_text(
                "module\n"
                "import all CslibFrontier.Demo.Hub\n"
                "public theorem client_use (n : Nat) : n + 0 = n := Nat.add_zero n\n",
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "client uses import all")
            base_all = _git(repo, "rev-parse", "HEAD")
            hub.write_text(base_hub + "\n-- comment\n", encoding="utf-8")
            _git(repo, "commit", "-am", "hub comment edit with import all client")
            prep_all = repo / "prep_all.out"
            self.assertEqual(sf.main([
                "prepare", "--root", str(repo), "--base", base_all,
                "--snapshot-out", str(repo / "snap_all.json"),
                "--modules-file", str(repo / "mods_all.txt"),
                "--github-output", str(prep_all),
            ]), 0)
            prep_all_txt = prep_all.read_text()
            self.assertIn("eligible=false", prep_all_txt)
            self.assertIn("import all", prep_all_txt)

            # 7. Relocating / deduplicating identical private helpers sets `has_private_changes=true`.
            _git(repo, "reset", "--hard", base)
            priv_base = (
                "module\n"
                "namespace S1\n"
                "private theorem helper : True := trivial\n"
                "end S1\n"
                "namespace S2\n"
                "end S2\n"
            )
            hub.write_text(priv_base, encoding="utf-8")
            _git(repo, "commit", "-am", "priv base")
            base_priv = _git(repo, "rev-parse", "HEAD")
            subprocess.run(["lake", "build", "CslibFrontier.Demo.Hub"], cwd=repo, check=True, capture_output=True)
            hub.write_text(
                "module\n"
                "namespace S1\n"
                "end S1\n"
                "namespace S2\n"
                "private theorem helper : True := trivial\n"
                "end S2\n",
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "move private helper across namespace")
            prep_move = repo / "prep_move.out"
            self.assertEqual(sf.main([
                "prepare", "--root", str(repo), "--base", base_priv,
                "--snapshot-out", str(repo / "snap_move.json"),
                "--modules-file", str(repo / "mods_move.txt"),
                "--github-output", str(prep_move),
            ]), 0)
            move_txt = prep_move.read_text()
            self.assertIn("eligible=true", move_txt)
            self.assertIn("has_private_changes=true", move_txt)


class WorkflowWiringTests(unittest.TestCase):
    def test_parallel_defs_step_behavior_with_and_without_private_helper_changes(self):
        steps = {
            s.get("name"): s
            for s in tfc.job_steps(tfc.WORKFLOW.read_text(encoding="utf-8"), "lean-checks")
        }
        pdef = steps["Parallel-definition and duplicate-statement notices (advisory)"]

        # 1. Certified + NO private helper changes -> exits 0, preserves attestation, skips scans.
        with tempfile.TemporaryDirectory(prefix="sig-fastlane-wf-") as tmp:
            runner_temp = Path(tmp)
            notices = runner_temp / "lean-advisory-notices.md"
            sentinel = "### Signature-Lock Attestation\n"
            notices.write_text(sentinel, encoding="utf-8")
            res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", pdef["run"]],
                cwd=ROOT,
                env=_clean_env({
                    "RUNNER_TEMP": str(runner_temp),
                    "SIG_FASTLANE_CERTIFIED": "true",
                    "SIG_FASTLANE_PRIVATE_CHANGES": "false",
                }),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertEqual(notices.read_text(encoding="utf-8"), sentinel)

        # 2. Certified + private helper changes -> preserves attestation AND runs `--theorems` only.
        with tempfile.TemporaryDirectory(prefix="sig-fastlane-wf-priv-") as tmp:
            tmp_path = Path(tmp)
            work = tmp_path / "work"
            work.mkdir()
            _init_repo(work)
            (work / "README").write_text("base\n", encoding="utf-8")
            _git(work, "add", "README")
            _git(work, "commit", "-m", "base")
            base_sha = _git(work, "rev-parse", "HEAD")
            (work / "README").write_text("head\n", encoding="utf-8")
            _git(work, "commit", "-am", "head")
            (work / "scripts/ci").mkdir(parents=True)
            shutil.copy2(ROOT / "scripts/ci/comparison_base.sh", work / "scripts/ci")
            (work / "scripts/parallel_defs.py").write_text(
                "import pathlib, sys\n"
                "args = sys.argv[1:]\n"
                "sf = pathlib.Path(args[args.index('--summary-file') + 1])\n"
                "kind = 'THEOREMS' if '--theorems' in args else 'DEFS'\n"
                "sf.open('a').write(f'RAN:{kind}\\n')\n",
                encoding="utf-8",
            )
            runner_temp = tmp_path / "runner_temp"
            runner_temp.mkdir()
            notices = runner_temp / "lean-advisory-notices.md"
            sentinel = "### Signature-Lock Attestation\n"
            notices.write_text(sentinel, encoding="utf-8")
            res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", pdef["run"]],
                cwd=work,
                env=_clean_env({
                    "RUNNER_TEMP": str(runner_temp),
                    "GITHUB_EVENT_NAME": "pull_request",
                    "RECORDED_BASE": base_sha,
                    "SIG_FASTLANE_CERTIFIED": "true",
                    "SIG_FASTLANE_PRIVATE_CHANGES": "true",
                }),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            out_txt = notices.read_text(encoding="utf-8")
            self.assertTrue(out_txt.startswith(sentinel), out_txt)
            self.assertIn("RAN:THEOREMS\n", out_txt)
            self.assertNotIn("RAN:DEFS\n", out_txt)

        prep = steps["Prepare SigSnapshot refactor fast-lane"]
        self.assertIn("github.event_name == 'pull_request'", prep["if"])
        self.assertIn("github.base_ref == 'main'", prep["if"])
        self.assertIn("steps.pr-handoff.outputs.restored == 'true'", prep["if"])
        self.assertIn("vars.DISABLE_SIG_FASTLANE != 'true'", prep["if"])
        self.assertIn("vars.FORCE_FULL_CI != 'true'", prep["if"])
        self.assertIn("vars.FORCE_FULL_CI != '1'", prep["if"])
        self.assertIn('echo "eligible=false"', prep["run"])
        cert = steps["Certify unchanged public signatures (SigSnapshot)"]
        self.assertIn('echo "certified=false"', cert["run"])
        fast_post = steps["Post-build audits (SigSnapshot fast-lane)"]
        self.assertIn("steps.sig-fastlane-certify.outcome == 'success'", fast_post["if"])
        self.assertIn("steps.sig-fastlane-certify.outputs.certified == 'true'", fast_post["if"])
        self.assertIn("--no-build-check", fast_post["run"])


if __name__ == "__main__":
    unittest.main()
