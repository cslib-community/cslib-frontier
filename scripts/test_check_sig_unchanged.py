#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and Lean integration tests for scripts/check_sig_unchanged.py and scripts/SigSnapshot.lean."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sig_unchanged as csu  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "check_sig_unchanged.py"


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
    exposed_body_hash: str = "",
    axioms: tuple[str, ...] = (),
) -> csu.DeclSig:
    exp = exported_kind if exported_kind is not None else ("axiom" if kind == "thm" else kind)
    return csu.DeclSig(
        module=module,
        name=name,
        kind=kind,
        exported_kind=exp,
        reducibility=reducibility,
        level_params=level_params,
        level_count=len(level_params),
        type_pp=type_pp,
        kernel_type=kernel_type,
        exposed_body_hash=exposed_body_hash,
        axioms=axioms,
    )


class CompareSnapshotTests(unittest.TestCase):
    def test_identical_snapshots_pass(self) -> None:
        d = _decl("Cslib.Demo.foo", axioms=("propext",))
        snap = csu.Snapshot(modules=("CslibFrontier.Demo",), declarations=(d,))
        report = csu.compare_snapshots(snap, snap)
        self.assertTrue(report.certified)
        self.assertEqual(report.unchanged_count, 1)
        self.assertEqual(report.removed, ())
        self.assertEqual(report.modified, ())
        md = csu.render_markdown(report)
        self.assertIn("PASS", md)
        self.assertIn("1/1 existing unchanged", md)

    def test_modified_kernel_type_fails_and_shows_diff(self) -> None:
        b = _decl(
            "Cslib.Demo.foo",
            type_pp="∀ {α : Type}, α → α",
            kernel_type="(forall {} (sort (succ 0)) (forall () #0 #1))",
        )
        a = _decl(
            "Cslib.Demo.foo",
            type_pp="∀ (α : Type), α → α",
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

    def test_same_pp_different_kernel_type_shows_kernel_diff(self) -> None:
        b = _decl("Cslib.Demo.f", type_pp="Nat → Nat", kernel_type="(forall () Nat Nat)")
        a = _decl("Cslib.Demo.f", type_pp="Nat → Nat", kernel_type="(forall {} Nat Nat)")
        report = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a,)),
        )
        self.assertFalse(report.certified)
        md = csu.render_markdown(report)
        self.assertIn("kernel before:", md)
        self.assertIn("kernel after:", md)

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
            exposed_body_hash="aaaa",
        )
        # Losing @[expose]
        a_unexp = _decl(
            "Cslib.Demo.MyAlias",
            kind="def",
            exported_kind="axiom",
            reducibility="",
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

        # Changing exposed body only
        a_body = _decl(
            "Cslib.Demo.MyAlias",
            kind="def",
            exported_kind="def",
            reducibility="reducible",
            type_pp="Type",
            kernel_type="(sort (succ 0))",
            exposed_body_hash="bbbb",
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

    def test_added_lemmas_modes(self) -> None:
        base = _decl("Cslib.Demo.old")
        new_thm = _decl("Cslib.Demo.new_simp", kind="thm", axioms=("propext",))
        new_def = _decl("Cslib.Demo.new_def", kind="def", exported_kind="def")
        s_before = csu.Snapshot(("CslibFrontier.Demo",), (base,))
        s_after_thm = csu.Snapshot(("CslibFrontier.Demo",), (base, new_thm))
        s_after_def = csu.Snapshot(("CslibFrontier.Demo",), (base, new_thm, new_def))

        # Strict mode rejects added public lemma
        r_strict = csu.compare_snapshots(s_before, s_after_thm)
        self.assertFalse(r_strict.certified)
        self.assertEqual([d.name for d in r_strict.disallowed_added], ["Cslib.Demo.new_simp"])

        # --allow-added-lemmas accepts added thm and lists it separately
        r_lem = csu.compare_snapshots(s_before, s_after_thm, allow_added_lemmas=True)
        self.assertTrue(r_lem.certified)
        self.assertEqual([d.name for d in r_lem.added_allowed], ["Cslib.Demo.new_simp"])
        self.assertIn("Added public API declarations (allowed)", csu.render_markdown(r_lem))

        # --allow-added-lemmas still rejects added def
        r_lem_def = csu.compare_snapshots(s_before, s_after_def, allow_added_lemmas=True)
        self.assertFalse(r_lem_def.certified)
        self.assertEqual([d.name for d in r_lem_def.disallowed_added], ["Cslib.Demo.new_def"])

        # --allow-added-public accepts both
        r_pub = csu.compare_snapshots(s_before, s_after_def, allow_added_public=True)
        self.assertTrue(r_pub.certified)
        self.assertEqual(len(r_pub.added_allowed), 2)

    def test_axioms_standard_vs_nonstandard_and_strict(self) -> None:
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

    def test_cli_snapshot_compare_and_json_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            d1 = _decl("Cslib.Demo.foo", axioms=("propext",))
            d2 = _decl("Cslib.Demo.bar", kind="thm", axioms=())
            csu.save_snapshot_file(p / "before.json", csu.Snapshot(("CslibFrontier.Demo",), (d1,)))
            csu.save_snapshot_file(
                p / "after.json", csu.Snapshot(("CslibFrontier.Demo",), (d1, d2))
            )

            # Strict fails with exit 1
            proc_fail = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPT),
                    "--before-snapshot",
                    str(p / "before.json"),
                    "--after-snapshot",
                    str(p / "after.json"),
                    "--json",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_fail.returncode, 1)
            payload_fail = json.loads(proc_fail.stdout)
            self.assertFalse(payload_fail["certified"])
            self.assertEqual(payload_fail["counts"]["disallowed_added"], 1)

            # --allow-added-lemmas passes with exit 0
            proc_ok = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPT),
                    "--before-snapshot",
                    str(p / "before.json"),
                    "--after-snapshot",
                    str(p / "after.json"),
                    "--allow-added-lemmas",
                    "--output",
                    str(p / "report.json"),
                    "--json",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            payload_ok = json.loads(proc_ok.stdout)
            self.assertTrue(payload_ok["certified"])
            self.assertEqual(payload_ok["counts"]["added_allowed"], 1)
            self.assertEqual(
                json.loads((p / "report.json").read_text(encoding="utf-8")), payload_ok
            )

            # Added lemma with sorryAx still fails even under --allow-added-lemmas
            d_sorry = _decl("Cslib.Demo.bad_lem", kind="thm", axioms=("sorryAx",))
            csu.save_snapshot_file(
                p / "after_sorry.json", csu.Snapshot(("CslibFrontier.Demo",), (d1, d_sorry))
            )
            proc_sorry = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPT),
                    "--before-snapshot",
                    str(p / "before.json"),
                    "--after-snapshot",
                    str(p / "after_sorry.json"),
                    "--allow-added-lemmas",
                    "--json",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_sorry.returncode, 1)
            self.assertEqual(
                json.loads(proc_sorry.stdout)["counts"]["non_standard_axioms"], 1
            )

    def test_error_exit_codes_for_missing_or_malformed_inputs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            bad = p / "bad.json"
            bad.write_text("{not json", encoding="utf-8")
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPT),
                    "--before-snapshot",
                    str(bad),
                    "--after-snapshot",
                    str(bad),
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 2)
            self.assertIn("failed to read snapshot", proc.stderr)

            proc_missing = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPT),
                    "--snapshot-out",
                    str(p / "out.json"),
                    "--lib-dir",
                    str(p / "does_not_exist"),
                    "--modules",
                    "CslibFrontier.Missing",
                    "--no-lake",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_missing.returncode, 2)
            self.assertIn("does not exist", proc_missing.stderr)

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
    """End-to-end kernel verification against real Lean 4 split `.olean` modules."""

    def _compile(self, root: Path, module: str, src: str) -> None:
        rel = Path(*module.split(".")).with_suffix(".lean")
        src_path = root / rel
        src_path.parent.mkdir(parents=True, exist_ok=True)
        src_path.write_text(src, encoding="utf-8")
        olean = src_path.with_suffix(".olean")
        env = {**os.environ, "LEAN_PATH": str(root)}
        proc = subprocess.run(
            ["lean", "-R", str(root), "-o", str(olean), str(src_path)],
            cwd=root,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertEqual(proc.returncode, 0, f"compile {module} failed:\n{proc.stdout}{proc.stderr}")

    def _capture_snapshot(self, lib_dir: Path, modules: list[str], out_path: Path) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                str(SCRIPT),
                "--snapshot-out",
                str(out_path),
                "--lib-dir",
                str(lib_dir),
                "--modules",
                *modules,
                "--no-lake",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertEqual(proc.returncode, 0, f"snapshot failed:\n{proc.stderr}")

    def _compare_snapshots_cli(
        self, before_snap: Path, after_snap: Path, *extra: str
    ) -> tuple[int, dict]:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                str(SCRIPT),
                "--before-snapshot",
                str(before_snap),
                "--after-snapshot",
                str(after_snap),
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
        self, before_dir: Path, after_dir: Path, modules: list[str], *extra: str
    ) -> tuple[int, dict]:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                str(SCRIPT),
                "--before-lib-dir",
                str(before_dir),
                "--after-lib-dir",
                str(after_dir),
                "--modules",
                *modules,
                "--no-lake",
                "--json",
                *extra,
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertIn(proc.returncode, (0, 1), f"unexpected exit {proc.returncode}:\n{proc.stderr}")
        return proc.returncode, json.loads(proc.stdout)

    def test_refactor_proof_private_import_privatization_and_hygiene_pass(self) -> None:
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

theorem add_zero_pub (n : Nat) : n + 0 = n := helper_zero n

theorem box_id {α : Type u} (x : α) : x = x := rfl

end
"""
        # Refactor: privatize `import Helper`, insert private helper above `inductive Color`
        # (shifting hygiene counters!), rewrite `posVal` proof with `omega`, rewrite `add_zero_pub`.
        after_src = """\
module
import Helper

private theorem priv_above (n : Nat) : n = n := rfl

public section

inductive Color where
  | red | blue

abbrev MyAlias := Nat

@[expose] def posVal (n : Nat) : { k : Nat // 0 < k } := ⟨n + 1, by omega⟩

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
            self._capture_snapshot(before_dir, ["Demo"], b_snap)
            self._capture_snapshot(after_dir, ["Demo"], a_snap)

            rc, data = self._compare_snapshots_cli(b_snap, a_snap)
            self.assertEqual(rc, 0, json.dumps(data, indent=2))
            self.assertTrue(data["certified"])
            self.assertEqual(data["counts"]["modified"], 0)
            self.assertEqual(data["counts"]["removed"], 0)
            self.assertEqual(data["counts"]["non_standard_axioms"], 0)
            # `by omega` introduced standard axioms into `posVal`: strict-axioms catches it.
            rc_strict, data_strict = self._compare_snapshots_cli(
                b_snap, a_snap, "--strict-axioms"
            )
            self.assertEqual(rc_strict, 1)
            self.assertGreaterEqual(data_strict["counts"]["axiom_expansions"], 1)

    def test_detects_binder_info_body_sorry_and_added_lemma(self) -> None:
        base_src = """\
module
public section
abbrev MyAlias := Nat
@[expose] def myFn (n : Nat) : Nat := n + 1
theorem id_thm {α : Type u} (x : α) : x = x := rfl
end
"""
        # 1. Added public lemma: fails strict, passes --allow-added-lemmas
        added_lem_src = base_src.replace(
            "end", "theorem zero_add_thm (n : Nat) : 0 + n = n := Nat.zero_add n\nend"
        )
        # 2. Binder info changed `{α}` -> `(α)`
        binder_src = base_src.replace("{α : Type u}", "(α : Type u)")
        # 3. Exposed alias body changed `Nat` -> `Int`
        body_src = base_src.replace("abbrev MyAlias := Nat", "abbrev MyAlias := Int")
        # 4. Proof introduces `sorry` via private helper
        sorry_src = (
            "module\nprivate theorem sneaky (x : α) : x = x := by sorry\n"
            "public section\n"
            "abbrev MyAlias := Nat\n"
            "@[expose] def myFn (n : Nat) : Nat := n + 1\n"
            "theorem id_thm {α : Type u} (x : α) : x = x := sneaky x\n"
            "end\n"
        )
        # 5. Removing @[expose] on myFn
        unexpose_src = base_src.replace("@[expose] def myFn", "def myFn")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "base"
            self._compile(bdir, "Mod", base_src)
            base_snap = root / "base.json"
            self._capture_snapshot(bdir, ["Mod"], base_snap)

            # Exercise direct `--before-lib-dir` / `--after-lib-dir` once on added_lem_src
            added_dir = root / "added"
            self._compile(added_dir, "Mod", added_lem_src)
            rc_strict, data_strict = self._run_certifier(bdir, added_dir, ["Mod"])
            self.assertEqual(rc_strict, 1)
            self.assertEqual(data_strict["counts"]["disallowed_added"], 1)

            added_snap = root / "added.json"
            self._capture_snapshot(added_dir, ["Mod"], added_snap)
            rc_allow, data_allow = self._compare_snapshots_cli(
                base_snap, added_snap, "--allow-added-lemmas"
            )
            self.assertEqual(rc_allow, 0, json.dumps(data_allow, indent=2))
            self.assertEqual(data_allow["counts"]["added_allowed"], 1)

            for label, src, expect_field in (
                ("binder-changed", binder_src, "modified"),
                ("body-changed", body_src, "modified"),
                ("sorry-private", sorry_src, "non_standard_axioms"),
                ("unexpose-def", unexpose_src, "modified"),
            ):
                with self.subTest(case=label):
                    adir = root / label
                    self._compile(adir, "Mod", src)
                    asnap = root / f"{label}.json"
                    self._capture_snapshot(adir, ["Mod"], asnap)
                    rc, data = self._compare_snapshots_cli(base_snap, asnap)
                    self.assertEqual(rc, 1, json.dumps(data, indent=2))
                    self.assertGreaterEqual(data["counts"][expect_field], 1)


if __name__ == "__main__":
    unittest.main()
