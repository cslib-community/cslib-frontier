#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and Lean tests for scripts/check_sig_unchanged.py and scripts/SigSnapshot.lean."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sig_unchanged as csu  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "check_sig_unchanged.py"
SNAP_TOOL = ROOT / "scripts" / "SigSnapshot.lean"


def _decl(
    name: str,
    *,
    module: str = "CslibFrontier.Demo",
    kind: str = "thm",
    exported_kind: str | None = None,
    reducibility: str = "",
    level_params: tuple[str, ...] = (),
    type_pp: str = "True",
    kernel_type: str = "True",
    exposed_body_hash: str | None = None,
    axioms: tuple[str, ...] = (),
    safety: str = "safe",
    is_noncomputable: bool = False,
    is_meta: bool = False,
    ir_phase: str = "all",
    is_protected: bool = False,
    is_class: bool = False,
    implemented_by: str = "",
    extern: str = "",
    instance_attrs: tuple[str, ...] = (),
) -> csu.DeclSig:
    exp = exported_kind if exported_kind is not None else ("axiom" if kind == "thm" else kind)
    if exposed_body_hash is None:
        body_hash = "0" * 64 if (kind == "def" and exp == "def") else ""
    else:
        body_hash = exposed_body_hash
    return csu.DeclSig(
        module=module,
        name=name,
        kind=kind,
        exported_kind=exp,
        safety=safety,
        is_noncomputable=is_noncomputable,
        is_meta=is_meta,
        ir_phase=ir_phase,
        reducibility=reducibility,
        is_protected=is_protected,
        is_class=is_class,
        implemented_by=implemented_by,
        extern=extern,
        instance_attrs=instance_attrs,
        level_params=level_params,
        level_count=len(level_params),
        type_pp=type_pp,
        kernel_type=kernel_type,
        exposed_body_hash=body_hash,
        axioms=axioms,
    )


class CompareSnapshotTests(unittest.TestCase):
    def test_identical_snapshots_pass_and_document_scope(self) -> None:
        d = _decl("Cslib.Demo.foo", axioms=("propext",))
        snap = csu.Snapshot(modules=("CslibFrontier.Demo",), declarations=(d,))
        report = csu.compare_snapshots(snap, snap, build_check="checked current")
        self.assertTrue(report.certified)
        self.assertEqual(report.unchanged_count, 1)
        self.assertEqual(report.removed, ())
        self.assertEqual(report.modified, ())
        md = csu.render_markdown(report)
        self.assertIn("PASS", md)
        self.assertIn("1/1 existing unchanged", md)
        self.assertIn("Build freshness:", md)
        self.assertIn("Unchecked surfaces:", md)
        self.assertIn("unexposed `public def` bodies", md)

    def test_modified_kernel_type_and_markdown_code_spans(self) -> None:
        b = _decl(
            "Cslib.Demo.foo",
            type_pp="∀ {α : Type}, |x| = `a`",
            kernel_type="(forall {} (sort (succ 0)) (forall () #0 #1))",
        )
        a = _decl(
            "Cslib.Demo.foo",
            type_pp="∀ (α : Type), |x| = `a`",
            kernel_type="(forall () (sort (succ 0)) (forall () #0 #1))",
        )
        report = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a,)),
        )
        self.assertFalse(report.certified)
        self.assertEqual(len(report.modified), 1)
        self.assertIn("kernel type changed", report.modified[0].reasons)
        md = csu.render_markdown(report)
        self.assertIn("FAIL", md)
        self.assertIn("before:", md)
        self.assertIn("after:", md)
        # Shows kernel diff alongside type_pp diff when both differ.
        self.assertIn("kernel before:", md)
        self.assertIn("kernel after:", md)
        # Bullet items do not escape `|` or emit `\` inside single backticks.
        self.assertNotIn("\\|", md)
        self.assertNotIn("\\`", md)
        self.assertIn("`` ∀ {α : Type}, |x| = `a` ``", md)

    def test_long_diff_windows_around_difference(self) -> None:
        prefix = "Nat → " * 50
        b = _decl("Cslib.Demo.long", type_pp=prefix + "Bool", kernel_type=prefix + "Bool")
        a = _decl("Cslib.Demo.long", type_pp=prefix + "Int", kernel_type=prefix + "Int")
        report = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a,)),
        )
        md = csu.render_markdown(report)
        self.assertIn("Bool", md)
        self.assertIn("Int", md)

    def test_removed_declaration_fails(self) -> None:
        b = _decl("Cslib.Demo.gone")
        report = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), ()),
        )
        self.assertFalse(report.certified)
        self.assertEqual([d.name for d in report.removed], ["Cslib.Demo.gone"])

    def test_def_visibility_reducibility_and_exposed_body_checks(self) -> None:
        b = _decl(
            "Cslib.Demo.MyAlias",
            kind="def",
            exported_kind="def",
            reducibility="reducible",
            type_pp="Type",
            kernel_type="(sort (succ 0))",
            exposed_body_hash="a" * 64,
        )
        a_unexp = _decl(
            "Cslib.Demo.MyAlias",
            kind="def",
            exported_kind="axiom",
            reducibility="reducible",
            type_pp="Type",
            kernel_type="(sort (succ 0))",
            exposed_body_hash="",
        )
        r1 = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_unexp,)),
        )
        self.assertFalse(r1.certified)
        self.assertTrue(any("export visibility" in s for s in r1.modified[0].reasons))

        a_body = _decl(
            "Cslib.Demo.MyAlias",
            kind="def",
            exported_kind="def",
            reducibility="reducible",
            type_pp="Type",
            kernel_type="(sort (succ 0))",
            exposed_body_hash="b" * 64,
        )
        r2 = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_body,)),
        )
        self.assertFalse(r2.certified)
        self.assertTrue(any("exposed definition body" in s for s in r2.modified[0].reasons))

        r3 = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_body,)),
            ignore_exposed_bodies=True,
        )
        self.assertTrue(r3.certified)

    def test_metadata_and_export_changes_fail_certification(self) -> None:
        base = _decl(
            "Cslib.Demo.item",
            kind="def",
            exported_kind="axiom",
            reducibility="semireducible",
            safety="safe",
            is_noncomputable=False,
            is_meta=False,
            ir_phase="all",
            is_protected=True,
            is_class=False,
            implemented_by="",
            extern="",
            instance_attrs=("global:100",),
        )
        cases = [
            ("safety", {"safety": "unsafe"}, "safety changed"),
            ("noncomputable", {"is_noncomputable": True}, "computability changed"),
            ("meta", {"is_meta": True}, "meta phase changed"),
            ("ir_phase", {"ir_phase": "comptime"}, "IR phase changed"),
            ("protected", {"is_protected": False}, "protected visibility changed"),
            ("class", {"is_class": True}, "class attribute changed"),
            ("implemented_by", {"implemented_by": "Bad.fn"}, "implemented_by changed"),
            ("extern", {"extern": "standard(all,\"c_fn\")"}, "extern attribute changed"),
            ("instance_drop", {"instance_attrs": ()}, "instance registration changed"),
            ("instance_prio", {"instance_attrs": ("global:2000",)}, "instance registration"),
            ("instance_scope", {"instance_attrs": ("scoped(A):100",)}, "instance registration"),
            ("unexposed_irred", {"reducibility": "irreducible"}, "reducibility changed"),
        ]
        for label, overrides, expect_sub in cases:
            with self.subTest(case=label):
                after = _decl(
                    "Cslib.Demo.item",
                    kind="def",
                    exported_kind="axiom",
                    reducibility=overrides.get("reducibility", "semireducible"),
                    safety=overrides.get("safety", "safe"),
                    is_noncomputable=overrides.get("is_noncomputable", False),
                    is_meta=overrides.get("is_meta", False),
                    ir_phase=overrides.get("ir_phase", "all"),
                    is_protected=overrides.get("is_protected", True),
                    is_class=overrides.get("is_class", False),
                    implemented_by=overrides.get("implemented_by", ""),
                    extern=overrides.get("extern", ""),
                    instance_attrs=overrides.get("instance_attrs", ("global:100",)),
                )
                rep = csu.compare_snapshots(
                    csu.Snapshot(("CslibFrontier.Demo",), (base,)),
                    csu.Snapshot(("CslibFrontier.Demo",), (after,)),
                )
                self.assertFalse(rep.certified)
                self.assertTrue(
                    any(expect_sub in r for r in rep.modified[0].reasons),
                    rep.modified[0].reasons,
                )

        # Dropping `module` on a theorem-only file changes exported_kind (`axiom` -> `thm`).
        t_mod = _decl("Cslib.Demo.t", kind="thm", exported_kind="axiom")
        t_cls = _decl("Cslib.Demo.t", kind="thm", exported_kind="thm")
        r_mod = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,)),
            csu.Snapshot(("CslibFrontier.Demo",), (t_cls,)),
        )
        self.assertFalse(r_mod.certified)
        self.assertTrue(any("export visibility" in r for r in r_mod.modified[0].reasons))

        # Dropping an `export` alias fails certification.
        exp = csu.ExportAlias("CslibFrontier.Demo", "foo", "Cslib.Demo.foo")
        r_exp = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), exports=(exp,)),
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), exports=()),
        )
        self.assertFalse(r_exp.certified)
        self.assertEqual(r_exp.removed_exports, (exp,))
        self.assertIn("Removed `export` aliases", csu.render_markdown(r_exp))

    def test_added_lemmas_modes_and_sorry_never_allowed(self) -> None:
        base = _decl("Cslib.Demo.old")
        new_thm = _decl("Cslib.Demo.new_simp", kind="thm", axioms=("propext",))
        new_def = _decl("Cslib.Demo.new_def", kind="def", exported_kind="def")
        bad_thm = _decl("Cslib.Demo.bad_thm", kind="thm", axioms=("sorryAx",))
        s_before = csu.Snapshot(("CslibFrontier.Demo",), (base,))
        s_after_thm = csu.Snapshot(("CslibFrontier.Demo",), (base, new_thm))
        s_after_def = csu.Snapshot(("CslibFrontier.Demo",), (base, new_thm, new_def))
        s_after_bad = csu.Snapshot(("CslibFrontier.Demo",), (base, bad_thm))

        r_strict = csu.compare_snapshots(s_before, s_after_thm)
        self.assertFalse(r_strict.certified)
        self.assertEqual([d.name for d in r_strict.disallowed_added], ["Cslib.Demo.new_simp"])

        r_lem = csu.compare_snapshots(s_before, s_after_thm, allow_added_lemmas=True)
        self.assertTrue(r_lem.certified)
        self.assertEqual([d.name for d in r_lem.added_allowed], ["Cslib.Demo.new_simp"])
        self.assertIn("Added public API declarations (allowed)", csu.render_markdown(r_lem))

        r_lem_def = csu.compare_snapshots(s_before, s_after_def, allow_added_lemmas=True)
        self.assertFalse(r_lem_def.certified)
        self.assertEqual([d.name for d in r_lem_def.disallowed_added], ["Cslib.Demo.new_def"])

        r_pub = csu.compare_snapshots(s_before, s_after_def, allow_added_public=True)
        self.assertTrue(r_pub.certified)
        self.assertEqual(len(r_pub.added_allowed), 2)

        # Added theorem with sorryAx is NEVER placed in added_allowed.
        r_bad = csu.compare_snapshots(s_before, s_after_bad, allow_added_lemmas=True)
        self.assertFalse(r_bad.certified)
        self.assertEqual(r_bad.added_allowed, ())
        self.assertEqual([d.name for d in r_bad.disallowed_added], ["Cslib.Demo.bad_thm"])
        self.assertEqual(len(r_bad.non_standard_axioms), 1)

    def test_axioms_standard_vs_nonstandard_extra_and_strict(self) -> None:
        b = _decl("Cslib.Demo.f", axioms=())
        a_std = _decl("Cslib.Demo.f", axioms=("Classical.choice", "propext"))
        a_sorry = _decl("Cslib.Demo.f", axioms=("sorryAx",))

        r_std = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_std,)),
        )
        self.assertTrue(r_std.certified)
        self.assertEqual(len(r_std.axiom_expansions), 1)

        r_strict = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_std,)),
            strict_axioms=True,
        )
        self.assertFalse(r_strict.certified)

        r_sorry = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_sorry,)),
        )
        self.assertFalse(r_sorry.certified)
        self.assertEqual(r_sorry.non_standard_axioms[0].non_standard, ("sorryAx",))

        # Extra exported non-public declaration with sorryAx also fails certification.
        extra = csu.AxiomIssue(
            module="CslibFrontier.Demo",
            name="Cslib.Demo.eq_aux",
            non_standard=("sorryAx",),
            all_axioms=("sorryAx",),
        )
        r_extra = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (b,), extra_exported_axioms=(extra,)),
        )
        self.assertFalse(r_extra.certified)
        self.assertEqual(len(r_extra.non_standard_axioms), 1)

    def test_cli_snapshot_compare_and_json_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            d1 = _decl("Cslib.Demo.foo", axioms=("propext",))
            d2 = _decl("Cslib.Demo.bar", kind="thm", axioms=())
            csu.save_snapshot_file(p / "before.json", csu.Snapshot(("CslibFrontier.Demo",), (d1,)))
            csu.save_snapshot_file(
                p / "after.json", csu.Snapshot(("CslibFrontier.Demo",), (d1, d2))
            )

            proc_fail = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--before-snapshot", str(p / "before.json"),
                    "--after-snapshot", str(p / "after.json"),
                    "--json",
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_fail.returncode, 1)
            payload_fail = json.loads(proc_fail.stdout)
            self.assertFalse(payload_fail["certified"])
            self.assertEqual(payload_fail["counts"]["disallowed_added"], 1)

            proc_ok = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--before-snapshot", str(p / "before.json"),
                    "--after-snapshot", str(p / "after.json"),
                    "--allow-added-lemmas",
                    "--output", str(p / "report.json"),
                    "--json",
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            payload_ok = json.loads(proc_ok.stdout)
            self.assertTrue(payload_ok["certified"])
            self.assertEqual(payload_ok["counts"]["added_allowed"], 1)
            self.assertEqual(
                json.loads((p / "report.json").read_text(encoding="utf-8")), payload_ok
            )


class ValidationAndIsolationTests(unittest.TestCase):
    """Tests covering Findings 3, 4, and 6 (isolation, freshness, CLI conflicts, schema checks)."""

    def test_finding6_rejects_duplicate_keys_and_missing_exposed_body_hash(self) -> None:
        d_bad = _decl("Cslib.Demo.f", axioms=("sorryAx",))
        d_ok = _decl("Cslib.Demo.f", axioms=())
        dup_snap = csu.Snapshot(("CslibFrontier.Demo",), (d_bad, d_ok))
        with self.assertRaises(csu.CertifierError):
            dup_snap.by_key()
        with self.assertRaises(csu.CertifierError):
            csu.Snapshot.from_dict(dup_snap.to_dict())

        # Omitted/empty exposedBodyHash on exported def fails closed (CertifierError).
        def_full = _decl(
            "Cslib.Demo.f", kind="def", exported_kind="def", exposed_body_hash="a" * 64
        )
        def_empty = _decl(
            "Cslib.Demo.f", kind="def", exported_kind="def", exposed_body_hash=""
        )
        with self.assertRaises(csu.CertifierError):
            csu.compare_snapshots(
                csu.Snapshot(("CslibFrontier.Demo",), (def_full,)),
                csu.Snapshot(("CslibFrontier.Demo",), (def_empty,)),
            )

    def test_finding6_strict_schema_malformed_inputs_and_exit_2(self) -> None:
        valid_decl = _decl("Cslib.Demo.f").to_dict()
        malformed_payloads: list[tuple[str, Any]] = [
            ("wrong_version", {"schema_version": 99, "declarations": []}),
            ("bool_version", {"schema_version": True, "declarations": []}),
            ("missing_version", {"declarations": []}),
            ("decl_not_dict", {"schema_version": 1, "declarations": [123]}),
            (
                "axioms_null",
                {"schema_version": 1, "declarations": [{**valid_decl, "axioms": None}]},
            ),
            (
                "axioms_str",
                {"schema_version": 1, "declarations": [{**valid_decl, "axioms": "propext"}]},
            ),
            (
                "level_params_null",
                {"schema_version": 1, "declarations": [{**valid_decl, "levelParams": None}]},
            ),
            (
                "level_count_str",
                {"schema_version": 1, "declarations": [{**valid_decl, "levelCount": "abc"}]},
            ),
            (
                "level_count_bool",
                {"schema_version": 1, "declarations": [{**valid_decl, "levelCount": True}]},
            ),
            ("modules_not_list", {"schema_version": 1, "modules": "Demo", "declarations": []}),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            good = p / "good.json"
            csu.save_snapshot_file(good, csu.Snapshot(("CslibFrontier.Demo",), (_decl("A"),)))
            for label, payload in malformed_payloads:
                with self.subTest(case=label):
                    bad = p / f"{label}.json"
                    bad.write_text(json.dumps(payload), encoding="utf-8")
                    proc = subprocess.run(
                        [
                            sys.executable, "-B", str(SCRIPT),
                            "--before-snapshot", str(good),
                            "--after-snapshot", str(bad),
                        ],
                        capture_output=True, text=True,
                    )
                    self.assertEqual(proc.returncode, 2, f"{label}: {proc.stderr}")

            # Invalid UTF-8 file -> exit 2 (not uncaught UnicodeDecodeError).
            utf_bad = p / "bad_utf8.json"
            utf_bad.write_bytes(b"\xff\xfe\xfd")
            proc_utf = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--before-snapshot", str(good),
                    "--after-snapshot", str(utf_bad),
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_utf.returncode, 2)

            # Unwritable --output (directory path) -> exit 2 (not uncaught IsADirectoryError).
            out_dir = p / "a_dir"
            out_dir.mkdir()
            proc_out = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--before-snapshot", str(good),
                    "--after-snapshot", str(good),
                    "--output", str(out_dir),
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_out.returncode, 2)

        # Missing executable raises CertifierError (exit 2), not uncaught FileNotFoundError.
        with patch("subprocess.run", side_effect=FileNotFoundError("lean not found")):
            with self.assertRaises(csu.CertifierError):
                csu._run_subprocess(["lean", "--version"])

    def test_finding6_jsonl_summary_validation_and_module_path_guards(self) -> None:
        good_row = json.dumps(_decl("Demo.f").to_dict())
        bad_jsonls = [
            # Count mismatch
            good_row + "\n" + json.dumps(
                {"summary": True, "modules": ["Demo"], "declarations": 0, "missing": []}
            ),
            # Duplicate summary
            json.dumps({"summary": True, "modules": [], "declarations": 0, "missing": []})
            + "\n"
            + json.dumps({"summary": True, "modules": [], "declarations": 0, "missing": []}),
            # Non-list modules
            json.dumps({"summary": True, "modules": "Demo", "declarations": 0, "missing": []}),
            # Duplicate declaration key
            good_row + "\n" + good_row + "\n" + json.dumps(
                {"summary": True, "modules": ["Demo"], "declarations": 2, "missing": []}
            ),
        ]
        for idx, text in enumerate(bad_jsonls):
            with self.subTest(case=idx):
                with self.assertRaises(csu.CertifierError):
                    csu.parse_snapshot_jsonl(text)

        for bad_mod in ("/etc/Foo.lean", "../Foo.lean", "-x", "Foo..Bar", "A\\B.lean", "..Foo"):
            with self.subTest(bad_mod=bad_mod):
                with self.assertRaises(csu.CertifierError):
                    csu._normalize_module_args([bad_mod])

    def test_finding4_rejects_conflicting_cli_combinations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            snap = p / "s.json"
            csu.save_snapshot_file(snap, csu.Snapshot(("Demo",), ()))
            ext_lib = p / "ext_lib"
            ext_lib.mkdir()
            bad_invocations = [
                ["--head", "HEAD"],
                ["--head", ""],
                ["--base", ""],
                ["--build-after", "--after-lib-dir", str(ext_lib)],
                ["--build-after", "--no-lake"],
                ["--build-after", "--no-build-check"],
                ["--no-lake", "--modules", "Demo"],
                ["--before-snapshot", str(snap), "--before-lib-dir", str(ext_lib)],
                ["--after-snapshot", str(snap), "--after-lib-dir", str(ext_lib)],
                ["--before-snapshot", str(snap), "--after-snapshot", str(snap), "--modules", "M"],
                ["--before-snapshot", str(snap), "--after-snapshot", str(snap), "--base", "main"],
                ["--snapshot-out", str(p / "o.json"), "--before-snapshot", str(snap)],
                ["--snapshot-out", str(p / "o.json"), "--lib-dir", str(ext_lib)],
                ["--lib-dir", str(ext_lib), "--before-snapshot", str(snap), "--after-snapshot",
                 str(snap)],
            ]
            for argv in bad_invocations:
                with self.subTest(argv=argv):
                    err = io.StringIO()
                    with contextlib.redirect_stderr(err):
                        rc = csu.main(["--root", str(p), *argv])
                    self.assertEqual(rc, 2)
                    self.assertIn("check_sig_unchanged: error:", err.getvalue())

    def test_finding3_isolated_worktree_seeding_and_pin_parity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "src"
            dst = root / "dst"
            src.mkdir()
            dst.mkdir()
            for d in (src, dst):
                (d / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
                (d / "lakefile.toml").write_text("name = \"demo\"\n", encoding="utf-8")

            # Prepare a real git repo as package `pkgA` inside `src/.lake/packages/pkgA`.
            pkg = src / ".lake" / "packages" / "pkgA"
            pkg.mkdir(parents=True)
            git_env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.org",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.org",
            }
            subprocess.run(["git", "init", "-b", "main"], cwd=pkg, env=git_env, check=True,
                           capture_output=True)
            (pkg / "Src.lean").write_text("def x := 1\n", encoding="utf-8")
            subprocess.run(["git", "add", "Src.lean"], cwd=pkg, env=git_env, check=True,
                           capture_output=True)
            subprocess.run(["git", "commit", "-m", "init"], cwd=pkg, env=git_env, check=True,
                           capture_output=True)
            rev = subprocess.check_output(
                ["git", "-C", str(pkg), "rev-parse", "HEAD"], text=True
            ).strip()
            (pkg / ".lake" / "build").mkdir(parents=True)
            (pkg / ".lake" / "build" / "trace.txt").write_text("orig\n", encoding="utf-8")
            (src / ".lake" / "config").mkdir(parents=True)
            (src / ".lake" / "config" / "cfg.json").write_text("{}\n", encoding="utf-8")
            manifest = json.dumps({"packages": [{"name": "pkgA", "type": "git", "rev": rev}]})
            (src / "lake-manifest.json").write_text(manifest, encoding="utf-8")
            (dst / "lake-manifest.json").write_text(manifest, encoding="utf-8")

            # Matching pins: seeds isolated real dirs (never a symlink!), independent inodes.
            csu._seed_isolated_lake_cache(src, dst)
            dst_pkgs = dst / ".lake" / "packages"
            self.assertTrue(dst_pkgs.is_dir())
            self.assertFalse(dst_pkgs.is_symlink())
            dst_trace = dst_pkgs / "pkgA" / ".lake" / "build" / "trace.txt"
            self.assertNotEqual(
                dst_trace.stat().st_ino,
                (pkg / ".lake" / "build" / "trace.txt").stat().st_ino,
            )
            dst_trace.write_text("mutated\n", encoding="utf-8")
            self.assertEqual(
                (pkg / ".lake" / "build" / "trace.txt").read_text(encoding="utf-8"), "orig\n"
            )
            (dst_pkgs / "pkgA" / ".git" / "HEAD").write_text("mutated\n", encoding="utf-8")
            self.assertNotEqual(
                (pkg / ".git" / "HEAD").read_text(encoding="utf-8"), "mutated\n"
            )

            # Pin mismatch fails closed and copies neither packages nor `.lake/config`.
            dst_bad = root / "dst_bad"
            dst_bad.mkdir()
            (dst_bad / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (dst_bad / "lakefile.toml").write_text("name = \"demo\"\n", encoding="utf-8")
            (dst_bad / "lake-manifest.json").write_text(manifest, encoding="utf-8")
            with self.assertRaises(csu.CertifierError):
                csu._seed_isolated_lake_cache(src, dst_bad)
            self.assertFalse((dst_bad / ".lake").exists())

    def test_changed_library_modules_discovery(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.org",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.org",
            }

            def git(*args: str) -> None:
                subprocess.run(["git", *args], cwd=repo, env=env, check=True, capture_output=True)

            git("init", "-b", "main")
            (repo / "CslibFrontier" / "Area").mkdir(parents=True)
            (repo / "CslibFrontier" / "Area" / "Keep.lean").write_text("module\n")
            (repo / "CslibFrontier" / "Area" / "Drop.lean").write_text("module\n")
            (repo / "CslibFrontier.lean").write_text("module\n")
            (repo / "README.md").write_text("hello\n")
            git("add", ".")
            git("commit", "-m", "base")

            git("checkout", "-b", "feat")
            (repo / "CslibFrontier" / "Area" / "Keep.lean").write_text("module\n-- edited\n")
            (repo / "CslibFrontier" / "Area" / "Drop.lean").unlink()
            (repo / "CslibFrontier" / "Area" / "NewMod.lean").write_text("module\n")
            (repo / "CslibFrontier.lean").write_text("module\n-- root\n")
            (repo / "README.md").write_text("changed\n")

            _, before_mods, after_mods = csu.changed_library_modules(repo, "main")
            self.assertEqual(
                before_mods,
                ["CslibFrontier.Area.Drop", "CslibFrontier.Area.Keep"],
            )
            self.assertEqual(
                after_mods,
                ["CslibFrontier.Area.Keep", "CslibFrontier.Area.NewMod"],
            )


@unittest.skipUnless(shutil.which("lean"), "needs Lean 4 toolchain")
class LeanEndToEndTests(unittest.TestCase):
    """End-to-end verification against real Lean 4 split and classic `.olean` modules."""

    def _compile(self, root: Path, module: str, src: str) -> None:
        rel = Path(*module.split(".")).with_suffix(".lean")
        src_path = root / rel
        src_path.parent.mkdir(parents=True, exist_ok=True)
        src_path.write_text(src, encoding="utf-8")
        olean = src_path.with_suffix(".olean")
        env = {**os.environ, "LEAN_PATH": str(root)}
        # Use `cwd=ROOT` so elan picks up the repo's `lean-toolchain` even with
        # `--default-toolchain none`.
        proc = subprocess.run(
            ["lean", "-R", str(root), "-o", str(olean), str(src_path)],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertEqual(
            proc.returncode, 0, f"compile {module} failed:\n{proc.stdout}{proc.stderr}"
        )

    def _capture_snapshot(
        self, lib_dir: Path, modules: list[str], out_path: Path, *extra: str
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [
                sys.executable, "-B", str(SCRIPT),
                "--snapshot-out", str(out_path),
                "--lib-dir", str(lib_dir),
                "--modules", *modules,
                "--no-lake",
                *extra,
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=60,
        )

    def _compare_snapshots_cli(
        self, before_snap: Path, after_snap: Path, *extra: str
    ) -> tuple[int, dict]:
        proc = subprocess.run(
            [
                sys.executable, "-B", str(SCRIPT),
                "--before-snapshot", str(before_snap),
                "--after-snapshot", str(after_snap),
                "--json",
                *extra,
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertIn(proc.returncode, (0, 1), f"unexpected exit {proc.returncode}:\n{proc.stderr}")
        return proc.returncode, json.loads(proc.stdout)

    def _run_certifier(
        self,
        before_dir: Path,
        after_dir: Path,
        modules: list[str],
        *extra: str,
        env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [
                sys.executable, "-B", str(SCRIPT),
                "--before-lib-dir", str(before_dir),
                "--after-lib-dir", str(after_dir),
                "--modules", *modules,
                "--no-lake",
                "--json",
                *extra,
            ],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )

    def test_refactor_proof_private_import_hygiene_and_universe_max_rename_pass(self) -> None:
        helper_src = (
            "module\npublic section\n"
            "theorem helper_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "end\n"
        )
        before_src = """\
module
public import Helper

public section

inductive Color where
  | red | blue

abbrev MyAlias := Nat

@[expose] def posVal (n : Nat) : { k : Nat // 0 < k } := ⟨n + 1, Nat.succ_pos n⟩

@[expose] def maxPair.{u, v} (α : Type u) (β : Type v) : Type (max u v) := PUnit

theorem add_zero_pub (n : Nat) : n + 0 = n := helper_zero n

theorem box_id {α : Type u} (x : α) : x = x := rfl

end
"""
        after_src = """\
module
import Helper

private theorem priv_above (n : Nat) : n = n := rfl

public section

inductive Color where
  | red | blue

abbrev MyAlias := Nat

@[expose] def posVal (n : Nat) : { k : Nat // 0 < k } := ⟨n + 1, by omega⟩

@[expose] def maxPair.{v, u} (α : Type v) (β : Type u) : Type (max v u) := PUnit

theorem add_zero_pub (n : Nat) : n + 0 = n := by
  have h := helper_zero n
  exact h

theorem box_id {α : Type v} (x : α) : x = x := by
  exact Eq.refl x

end

private theorem priv_below (n : Nat) : n + 0 = n := Nat.add_zero n
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            before_dir = root / "before"
            after_dir = root / "after"
            self._compile(before_dir, "Helper", helper_src)
            self._compile(after_dir, "Helper", helper_src)
            self._compile(before_dir, "Demo", before_src)
            self._compile(after_dir, "Demo", after_src)

            b_snap = root / "before.json"
            a_snap = root / "after.json"
            r_b = self._capture_snapshot(before_dir, ["Demo"], b_snap)
            self.assertEqual(r_b.returncode, 0, r_b.stderr)
            r_a = self._capture_snapshot(after_dir, ["Demo"], a_snap)
            self.assertEqual(r_a.returncode, 0, r_a.stderr)

            # Verify SHA-256 hex digest length (64 chars) on exposed defs.
            snap_data = json.loads(b_snap.read_text(encoding="utf-8"))
            pos_rec = next(d for d in snap_data["declarations"] if d["name"] == "posVal")
            self.assertRegex(pos_rec["exposedBodyHash"], r"^[0-9a-f]{64}$")

            rc, data = self._compare_snapshots_cli(b_snap, a_snap)
            self.assertEqual(rc, 0, json.dumps(data, indent=2))
            self.assertTrue(data["certified"])
            self.assertEqual(data["counts"]["modified"], 0)
            self.assertEqual(data["counts"]["removed"], 0)
            self.assertEqual(data["counts"]["non_standard_axioms"], 0)

            rc_strict, data_strict = self._compare_snapshots_cli(
                b_snap, a_snap, "--strict-axioms"
            )
            self.assertEqual(rc_strict, 1)
            self.assertGreaterEqual(data_strict["counts"]["axiom_expansions"], 1)

    def test_finding1_match_aux_defaults_classic_private_and_internal_names(self) -> None:
        mod_before = """\
module
public section
namespace F1
structure S where
  x : Nat := 0

@[expose] def matchBool (b : Bool) : Nat := match b with | true => 1 | false => 2
@[expose] def matchNat (n : Nat) : Nat := match n with | 0 => 1 | 1 => 2 | _ => 3
@[expose] def matchPred (b : Bool) : Prop := match b with | true => True | false => False

mutual
  @[expose] def ev : Nat → Bool
    | 0 => true
    | n + 1 => od n
  termination_by n => n
  @[expose] def od : Nat → Bool
    | 0 => false
    | n + 1 => ev n
  termination_by n => n
end

theorem thmMatch (n : Nat) :
    (match n with | 0 => True | 1 => False | _ => False) → n < 2 := by
  intro h; match n with | 0 => decide | 1 => cases h | _ + 2 => cases h

@[expose] def _h : Nat := 0
@[expose] def usesH : Nat := _h
theorem eq_1 : True := trivial
end F1
end
"""
        mod_after = """\
module
public section
namespace F1
structure S where
  x : Nat := 99

@[expose] def matchBool (b : Bool) : Nat := match b with | false => 1 | true => 2
@[expose] def matchNat (n : Nat) : Nat := match n with | 1 => 1 | 0 => 2 | _ => 3
@[expose] def matchPred (b : Bool) : Prop := match b with | false => True | true => False

mutual
  @[expose] def ev : Nat → Bool
    | 0 => false
    | n + 1 => od n
  termination_by n => n
  @[expose] def od : Nat → Bool
    | 0 => true
    | n + 1 => ev n
  termination_by n => n
end

theorem thmMatch (n : Nat) :
    (match n with | 1 => True | 0 => False | _ => False) → n < 2 := by
  intro h; match n with | 0 => cases h | 1 => decide | _ + 2 => cases h

@[expose] def _h : Nat := 1
@[expose] def usesH : Nat := _h
theorem eq_1 : False := by sorry
end F1
end
"""
        classic_before = "private def privH : Nat := 0\ndef pubF : Nat := privH\n"
        classic_after = "private def privH : Nat := 1\ndef pubF : Nat := privH\n"

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "before"
            adir = root / "after"
            self._compile(bdir, "Mod", mod_before)
            self._compile(adir, "Mod", mod_after)
            proc = self._run_certifier(bdir, adir, ["Mod"])
            self.assertEqual(proc.returncode, 1, proc.stderr)
            data = json.loads(proc.stdout)
            modified_names = {m["name"] for m in data["modified"]}
            for expected in (
                "F1.S.x._default",
                "F1.matchBool",
                "F1.matchNat",
                "F1.matchPred",
                "F1.ev",
                "F1.od",
                "F1.thmMatch",
                "F1._h",
                "F1.eq_1",
            ):
                self.assertIn(expected, modified_names, f"missed {expected}: {modified_names}")
            bad_ax = {a["name"] for a in data["non_standard_axioms"]}
            self.assertIn("F1.eq_1", bad_ax)

            # Classic (non-module) `.olean` private helper change is caught on `pubF`.
            cb = root / "c_before"
            ca = root / "c_after"
            self._compile(cb, "Classic", classic_before)
            self._compile(ca, "Classic", classic_after)
            proc_c = self._run_certifier(cb, ca, ["Classic"])
            self.assertEqual(proc_c.returncode, 1, proc_c.stderr)
            cdata = json.loads(proc_c.stdout)
            self.assertIn("pubF", {m["name"] for m in cdata["modified"]})

    def test_finding2_safety_computability_phase_and_api_metadata(self) -> None:
        before_src = """\
module
public section
namespace F2
def helper : Nat := 1
@[expose] def safeDef : Nat := 1
opaque safeOp : Nat
inductive SafeInd : Type | mk
inductive SafePropInd : Prop | mk
@[expose] def compFn : Nat := 1
@[expose] def rtFn : Nat := 2
@[expose] def implFn : Nat := 3
class PClass : Prop where ok : True
instance instP : PClass := ⟨trivial⟩
class TClass (α : Type) where val : α
instance (priority := 100) instPrio : TClass Nat := ⟨0⟩
instance instScope : TClass Bool := ⟨true⟩
structure SProp : Prop where ok : True
protected def protFn : Nat := 4
def unexpDef : Nat := 5
end F2
export F2 (protFn)
end
"""
        after_src = """\
module
public section
namespace F2
def helper : Nat := 1
@[expose] unsafe def safeDef : Nat := 1
unsafe opaque safeOp : Nat
unsafe inductive SafeInd : Type | mk
unsafe inductive SafePropInd : Prop | mk
@[expose] noncomputable def compFn : Nat := 1
@[expose] meta def rtFn : Nat := 2
@[expose, implemented_by F2.helper] def implFn : Nat := 3
class PClass : Prop where ok : True
theorem instP : PClass := ⟨trivial⟩
class TClass (α : Type) where val : α
instance (priority := 2000) instPrio : TClass Nat := ⟨0⟩
scoped instance instScope : TClass Bool := ⟨true⟩
class SProp : Prop where ok : True
def protFn : Nat := 4
@[irreducible] def unexpDef : Nat := 5
end F2
end
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "before"
            adir = root / "after"
            self._compile(bdir, "Mod", before_src)
            self._compile(adir, "Mod", after_src)
            proc = self._run_certifier(bdir, adir, ["Mod"])
            self.assertEqual(proc.returncode, 1, proc.stderr)
            data = json.loads(proc.stdout)
            modified_names = {m["name"] for m in data["modified"]}
            for expected in (
                "F2.safeDef",
                "F2.safeOp",
                "F2.SafeInd",
                "F2.SafePropInd",
                "F2.compFn",
                "F2.rtFn",
                "F2.implFn",
                "F2.instP",
                "F2.instPrio",
                "F2.instScope",
                "F2.SProp",
                "F2.protFn",
                "F2.unexpDef",
            ):
                self.assertIn(expected, modified_names, f"missed {expected}: {modified_names}")
            self.assertEqual(len(data["removed_exports"]), 1)
            self.assertEqual(data["removed_exports"][0]["alias"], "protFn")

            # Dropping `module` on a theorem-only file is also caught.
            tb = root / "t_before"
            ta = root / "t_after"
            self._compile(
                tb, "ThmOnly", "module\npublic section\ntheorem t : True := trivial\nend\n"
            )
            self._compile(ta, "ThmOnly", "theorem t : True := trivial\n")
            proc_t = self._run_certifier(tb, ta, ["ThmOnly"])
            self.assertEqual(proc_t.returncode, 1, proc_t.stderr)
            self.assertIn("t", {m["name"] for m in json.loads(proc_t.stdout)["modified"]})

    def test_finding4_5_6_isolation_freshness_sha256_and_traversal(self) -> None:
        dep_src = "module\npublic section\ndef depVal : Nat := 1\nend\n"
        main_src = (
            "module\npublic import Dep\npublic section\n"
            "theorem ok : depVal = depVal := rfl\nend\n"
        )

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "before"
            adir = root / "after"
            self._compile(bdir, "Dep", dep_src)
            self._compile(bdir, "Main", main_src)
            self._compile(adir, "Dep", dep_src)
            self._compile(adir, "Main", main_src)

            # Remove Dep.olean from `before` while polluting LEAN_PATH with `after`.
            for suffix in (".olean", ".olean.server", ".olean.private"):
                p = bdir / f"Dep{suffix}"
                if p.exists():
                    p.unlink()
            env_polluted = {**os.environ, "LEAN_PATH": str(adir)}
            proc_iso = self._run_certifier(bdir, adir, ["Main"], env=env_polluted)
            self.assertEqual(
                proc_iso.returncode,
                2,
                f"expected exit 2 on missing Dep.olean, got {proc_iso.returncode}:\n"
                f"{proc_iso.stdout}{proc_iso.stderr}",
            )

            # Stale `.olean` check: touch Main.lean newer than Main.olean in `after`.
            src_main = adir / "Main.lean"
            future = (adir / "Main.olean").stat().st_mtime + 10.0
            os.utime(src_main, (future, future))
            snap_out = root / "stale.json"
            proc_stale = self._capture_snapshot(adir, ["Main"], snap_out)
            self.assertEqual(proc_stale.returncode, 2, proc_stale.stderr)
            self.assertIn("stale", proc_stale.stderr)
            proc_skip = self._capture_snapshot(adir, ["Main"], snap_out, "--no-build-check")
            self.assertEqual(proc_skip.returncode, 0, proc_skip.stderr)

            # SigSnapshot.lean itself rejects traversal module names on stdin.
            proc_trav = subprocess.run(
                ["lean", "--run", str(SNAP_TOOL), str(adir)],
                cwd=ROOT,
                input="/etc/Foo\n",
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(proc_trav.returncode, 0)
            self.assertIn("invalid module name", proc_trav.stderr)

            # Cross-check SigSnapshot.lean's pure-Lean SHA-256 against hashlib.sha256.
            vectors = ["", "a", "abc", "x" * 55, "x" * 56, "x" * 63, "x" * 64, "x" * 119, "λ∀→"]
            lean_check = (
                SNAP_TOOL.read_text(encoding="utf-8").split("unsafe def main")[0]
                + "\ndef main : IO Unit := do\n"
                + "".join(
                    f"  IO.println (CslibFrontierScripts.SigSnapshot.sha256 {json.dumps(v)})\n"
                    for v in vectors
                )
            )
            sha_file = root / "CheckSha.lean"
            sha_file.write_text(lean_check, encoding="utf-8")
            proc_sha = subprocess.run(
                ["lean", "--run", str(sha_file)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(proc_sha.returncode, 0, proc_sha.stderr)
            got = [line.strip() for line in proc_sha.stdout.splitlines() if line.strip()]
            expected = [hashlib.sha256(v.encode("utf-8")).hexdigest() for v in vectors]
            self.assertEqual(got, expected)

    def test_detects_binder_info_body_sorry_and_added_lemma(self) -> None:
        base_src = """\
module
public section
abbrev MyAlias := Nat
@[expose] def myFn (n : Nat) : Nat := n + 1
theorem id_thm {α : Type u} (x : α) : x = x := rfl
end
"""
        added_lem_src = base_src.replace(
            "end", "theorem zero_add_thm (n : Nat) : 0 + n = n := Nat.zero_add n\nend"
        )
        mutated_src = (
            "module\nprivate theorem sneaky (x : α) : x = x := by sorry\n"
            "public section\n"
            "abbrev MyAlias := Int\n"
            "def myFn (n : Nat) : Nat := n + 1\n"
            "theorem id_thm (α : Type u) (x : α) : x = x := sneaky x\n"
            "end\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "base"
            added_dir = root / "added"
            mut_dir = root / "mut"
            self._compile(bdir, "Mod", base_src)
            self._compile(added_dir, "Mod", added_lem_src)
            self._compile(mut_dir, "Mod", mutated_src)

            base_snap = root / "base.json"
            added_snap = root / "added.json"
            mut_snap = root / "mut.json"
            for d, out in ((bdir, base_snap), (added_dir, added_snap), (mut_dir, mut_snap)):
                r = self._capture_snapshot(d, ["Mod"], out)
                self.assertEqual(r.returncode, 0, r.stderr)

            rc_s, d_s = self._compare_snapshots_cli(base_snap, added_snap)
            self.assertEqual(rc_s, 1)
            self.assertEqual(d_s["counts"]["disallowed_added"], 1)

            rc_a, d_a = self._compare_snapshots_cli(
                base_snap, added_snap, "--allow-added-lemmas"
            )
            self.assertEqual(rc_a, 0, json.dumps(d_a, indent=2))
            self.assertEqual(d_a["counts"]["added_allowed"], 1)

            rc_m, d_m = self._compare_snapshots_cli(base_snap, mut_snap)
            self.assertEqual(rc_m, 1)
            mods = {m["name"]: m["reasons"] for m in d_m["modified"]}
            self.assertIn("MyAlias", mods)
            self.assertIn("myFn", mods)
            self.assertIn("id_thm", mods)
            self.assertTrue(any("exposed definition body" in r for r in mods["MyAlias"]))
            self.assertTrue(any("export visibility" in r for r in mods["myFn"]))
            self.assertTrue(any("kernel type changed" in r for r in mods["id_thm"]))
            self.assertEqual(d_m["counts"]["non_standard_axioms"], 1)


if __name__ == "__main__":
    unittest.main()
