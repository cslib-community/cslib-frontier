"""Report-only S4 scanner regressions: literals, primes, attributes and unknown targets."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
import pathlib
import sys
import tempfile
import subprocess
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_tidy_usage as command
import lean_outputs as lo


class TidyUsageTests(unittest.TestCase):
    def test_private_counts_use_types_not_names_and_exclude_generated_children(self):
        with tempfile.TemporaryDirectory() as directory:
            path = pathlib.Path(directory) / "Source.lean"
            path.write_text("private theorem plainName : Raw f := proof\n"
                            "private theorem tidyNamed : Plain f := proof\n")
            source = lo.Source(path)
            raw = {"m": "X", "tidy": ["Raw"], "r": [1, 0, 1, 42, 1, 16, 1, 25]}
            constants = {"_private.X.0.plainName": raw,
                         "_private.X.0.plainName.eq_1": raw,
                         "_private.X.0.generated": {**raw, "r": None},
                         "_private.X.0.tidyNamed": {**raw, "tidy": [],
                             "r": [2, 0, 2, 44, 2, 16, 2, 25]}}
            found = command.private_tidy_declarations(constants, lambda _: source)
            self.assertEqual([r["name"] for r in found["X"]], ["_private.X.0.plainName"])

    def test_bridges_mask_nested_comments_and_literals_but_keep_primed_identifiers(self):
        text = '''
/- h.tidy /- nested.of_tidy -/ -/
def s := "h.tidy"
def raw := r#"h.of_tidy"#
def char := '.'
theorem f' := h'.tidy
theorem g := ComputableInPolyTime.of_tidy h
theorem ignored := h.tidy' -- a different identifier
'''
        rows = command.tidy_source_signals(text, set())["bridges"]
        self.assertEqual(rows, [{"line": 6, "bridge": "tidy"},
                                {"line": 7, "bridge": "of_tidy"}])

    def test_anonymous_private_instance_counts_once_without_generated_children(self):
        with tempfile.TemporaryDirectory() as directory:
            path = pathlib.Path(directory) / "Source.lean"
            path.write_text("private instance : Raw := proof\n")
            source = lo.Source(path)
            row = {"m": "X", "tidy": ["Raw"], "r": [1, 0, 1, 31, 1, 8, 1, 16]}
            owner = "_private.X.0.instProbeFact"
            constants = {owner: row, owner + ".eq_1": row, owner + "._proof_1": row}
            found = command.private_tidy_declarations(constants, lambda _: source)
            self.assertEqual([r["name"] for r in found["X"]], [owner])
            # Excluding a generated child must not depend on the owner's type being tidy.
            constants[owner] = {**row, "tidy": []}
            self.assertEqual(command.private_tidy_declarations(constants, lambda _: source), {})

    def test_inline_and_command_attributes_count_targets_not_commands(self):
        text = '''@[local fun_prop]
private theorem helper : Raw f := old
attribute [local fun_prop] helper Namespace.raw plain missing in
example : True := by trivial
@[fun_prop] theorem global : Raw g := old
-- attribute [local fun_prop] phantom
'''
        rows = command.tidy_source_signals(text, {"_private.X.0.helper", "Namespace.raw"},
                                     {"plain"})
        self.assertEqual([r["target"] for r in rows["local_tidy_fun_prop"]],
                         ["helper", "helper", "Namespace.raw"])
        self.assertEqual(rows["unresolved_local_fun_prop"], [{"line": 3, "target": "missing"}])

    def test_multiline_attributes_and_unknown_shape_remain_visible(self):
        text = '''@[simp, local fun_prop]
private lemma foo' : Raw f := old
@[local fun_prop]
macro "unknown" : term => `(True)
'''
        rows = command.tidy_source_signals(text, {"Ns.foo'"})
        self.assertEqual(rows["local_tidy_fun_prop"][0]["target"], "foo'")
        self.assertEqual(rows["unresolved_local_fun_prop"], [{"line": 3, "target": None}])

    def test_ambiguous_suffix_is_conservative(self):
        rows = command.tidy_source_signals("attribute [local fun_prop] rule", {"A.rule", "B.rule"})
        self.assertEqual(rows["local_tidy_fun_prop"][0]["candidates"], ["A.rule", "B.rule"])

    def test_multiline_attribute_targets_stop_at_next_command(self):
        text = "attribute [local fun_prop]\n  first\n  second in\nexample : True := by trivial"
        rows = command.tidy_source_signals(text, {"Ns.first", "Ns.second"})
        self.assertEqual([r["target"] for r in rows["local_tidy_fun_prop"]], ["first", "second"])

    def test_indented_declarations_after_attribute_are_not_swallowed(self):
        text = (
            "attribute [local fun_prop] foo def'\n"
            "  @[simp]\n"
            "  private theorem bar : Raw f := old\n"
            "  attribute [scoped fun_prop] baz\n"
            "  def qux : Nat := 0\n"
        )
        rows = command.tidy_source_signals(text, {"Ns.foo", "Ns.def'", "Ns.baz"}, {"bar", "qux"})
        self.assertEqual([r["target"] for r in rows["local_tidy_fun_prop"]], ["foo", "def'", "baz"])
        self.assertEqual(rows["unresolved_local_fun_prop"], [])

    def test_negative_top_is_rejected(self):
        report = {"internal_prefixes": [], "modules": [], "totals": {},
                  "files_mentioning_tidy": 0, "notes": []}
        with self.assertRaises(ValueError):
            command.tidy_usage_markdown(report, top=-1)
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as e:
            command.main(["--top", "-1"])
        self.assertEqual(e.exception.code, 2)

    def test_scoped_priorities_options_and_stacked_attribute_blocks(self):
        text = '''@[scoped fun_prop]
theorem scopedRule : Raw f := old
@[local fun_prop 1000]
private theorem prioRule : Raw f := old
@[scoped fun_prop (disch := by simp [a, b]), simp]
theorem optRule : Raw f := old
@[local fun_prop]
@[simp]
private theorem stackedRule : Raw f := old
@[scoped fun_prop]
/-- Docstring between stacked attributes. -/
@[expose]
public theorem docStackedRule : Raw f := old
attribute [scoped fun_prop (disch := by simp [a, b])] cmdRule1 cmdRule2 in
example : True := by trivial
@[fun_prop]
theorem globalRule : Raw f := old
@[local fun_prop_extra]
theorem prefixMismatch : Raw f := old
@[local -fun_prop]
theorem erasedRule : Raw f := old
@[local simp, fun_prop]
theorem localOnlyOnSimp : Raw f := old
@[simp (disch := local fun_prop)]
theorem nestedMention : Raw f := old
'''
        tidy_names = {
            "Ns.scopedRule", "Ns.prioRule", "Ns.optRule", "Ns.stackedRule",
            "Ns.docStackedRule", "Ns.cmdRule1", "Ns.cmdRule2",
            "Ns.globalRule", "Ns.prefixMismatch", "Ns.erasedRule",
            "Ns.localOnlyOnSimp", "Ns.nestedMention",
        }
        rows = command.tidy_source_signals(text, tidy_names)
        self.assertEqual(
            [r["target"] for r in rows["local_tidy_fun_prop"]],
            ["scopedRule", "prioRule", "optRule", "stackedRule", "docStackedRule",
             "cmdRule1", "cmdRule2"],
        )
        self.assertEqual(
            [r["line"] for r in rows["local_tidy_fun_prop"]],
            [1, 3, 5, 7, 10, 14, 14],
        )
        self.assertEqual(rows["unresolved_local_fun_prop"], [])

    def test_tidy_usage_report_reads_and_masks_each_file_once_and_preserves_hash(self):
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            (root / "CslibFrontier/Pkg").mkdir(parents=True)
            (root / "CslibFrontier/Internal").mkdir(parents=True)
            (root / "guide").mkdir()
            agg = root / "CslibFrontier.lean"
            inc = root / "CslibFrontier/Pkg/Use.lean"
            exc = root / "CslibFrontier/Internal/Skip.lean"
            agg.write_text("import CslibFrontier.Pkg.Use\n")
            inc.write_text(
                "@[scoped fun_prop]\n@[simp]\nprivate theorem privRule : ComputableTidily := h.tidy\n"
                "attribute [local fun_prop] pubRule\n"
            )
            exc.write_text("@[local fun_prop]\ntheorem skipped : ComputableTidily := h.tidy\n")

            class FakeLib:
                build_dir = root / ".lake/build/lib/lean"
                ileans = {"CslibFrontier.Pkg.Use": {}, "CslibFrontier.Internal.Skip": {}}
                modules = set(ileans)
                constants = {
                    "Pub.pubRule": {"m": "CslibFrontier.Pkg.Use", "tidy": ["ComputableTidily"], "r": None},
                    "_private.CslibFrontier.Pkg.Use.0.privRule": {
                        "m": "CslibFrontier.Pkg.Use", "tidy": ["ComputableTidily"],
                        "r": [3, 0, 3, 45, 3, 16, 3, 24],
                    },
                }

                def source(self, m: str) -> lo.Source:
                    return lo.Source(root / (m.replace(".", "/") + ".lean"))

            expected_hash = hashlib.sha256()
            for p in (agg, exc, inc):
                expected_hash.update(p.relative_to(root).as_posix().encode() + b"\0")
                expected_hash.update(p.read_bytes() + b"\0")

            read_bytes_paths: list[pathlib.Path] = []
            read_text_paths: list[pathlib.Path] = []
            orig_read_bytes = pathlib.Path.read_bytes
            orig_read_text = pathlib.Path.read_text

            def tracked_read_bytes(self_path: pathlib.Path) -> bytes:
                read_bytes_paths.append(self_path)
                return orig_read_bytes(self_path)

            def tracked_read_text(self_path: pathlib.Path, *args, **kwargs) -> str:
                read_text_paths.append(self_path)
                return orig_read_text(self_path, *args, **kwargs)

            git_ok = subprocess.CompletedProcess([], 0, stdout="deadbeef\n", stderr="")
            with patch.object(command, "ROOT", root), \
                    patch.object(lo, "ROOT", root), \
                    patch.object(command, "source_path",
                                 side_effect=lambda m: root / (m.replace(".", "/") + ".lean")), \
                    patch.object(command, "collect_declarations", return_value=({}, {})), \
                    patch.object(command, "run", return_value=git_ok), \
                    patch.object(command, "masks", wraps=command.masks) as mock_masks, \
                    patch.object(pathlib.Path, "read_bytes", tracked_read_bytes), \
                    patch.object(pathlib.Path, "read_text", tracked_read_text):
                report = command.tidy_usage_report(FakeLib(), ("CslibFrontier/Internal/",))

            self.assertEqual(mock_masks.call_count, 1)
            self.assertEqual(read_bytes_paths, [agg, exc, inc])
            # `lib.source` reads `inc` once for private declaration span selection; the scan loop itself does not.
            self.assertNotIn(exc, read_text_paths)
            self.assertEqual(report["provenance"]["scanned_source_sha256"],
                             expected_hash.hexdigest())
            self.assertEqual(len(report["modules"]), 1)
            row = report["modules"][0]
            self.assertTrue(row["mentions_tidy"])
            self.assertEqual([r["target"] for r in row["local_tidy_fun_prop"]],
                             ["privRule", "pubRule"])
            self.assertEqual(row["counts"]["local_tidy_fun_prop"], 2)
            self.assertEqual(row["counts"]["bridge_occurrences"], 1)

    def test_command_has_no_update_or_allow_increase_mode(self):
        for option in ("--update", "--allow-increase"):
            with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as e:
                command.main([option])
            self.assertEqual(e.exception.code, 2)

    def test_boundary_rejects_absolute_and_parent_paths(self):
        for prefix in ("/tmp/", "../CslibFrontier/", "CslibFrontier"):
            with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as e:
                command.main(["--internal-prefix", prefix])
            self.assertEqual(e.exception.code, 2)

    def test_positive_counts_do_not_fail_or_write_a_baseline(self):
        report = {"provenance": {"revision": "test"}, "internal_prefixes": [],
                  "modules": [], "totals": {"bridges": 100}, "notes": [],
                  "files_mentioning_tidy": 1}
        with patch.object(command, "check_outputs", return_value="unchecked"), \
                patch.object(command, "Library"), \
                patch.object(command, "tidy_usage_report", return_value=report), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(command.main([]), 0)
        self.assertEqual(report["provenance"]["outputs"], "unchecked")


@unittest.skipUnless(os.environ.get("TIDY_USAGE_NATIVE") == "1",
                     "set TIDY_USAGE_NATIVE=1 for isolated Lean metadata fixtures")
class NativeMetadataTests(unittest.TestCase):
    def test_three_authored_private_tidy_declarations_include_anonymous_instance(self):
        with tempfile.TemporaryDirectory(prefix="tidy-usage-instance-") as directory:
            root = pathlib.Path(directory)
            src = root / "AnonymousInstance.lean"
            src.write_text("module\n@[expose] public section\n"
                "def ComputableTidilyProbe (_ : Nat) : Prop := True\n"
                "class ProbeFact (p : Prop) : Prop where\n  out : p\n"
                "private instance : ProbeFact (ComputableTidilyProbe 0) := ⟨by trivial⟩\n"
                "private instance namedControl : ProbeFact (ComputableTidilyProbe 1) := ⟨by trivial⟩\n"
                "private theorem namedTheorem : ComputableTidilyProbe 2 := by trivial\n")
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-R", str(root),
                            str(src), "-o", str(root / "AnonymousInstance.olean"), "-i",
                            str(root / "AnonymousInstance.ilean")], cwd=lo.ROOT, check=True,
                           capture_output=True, text=True)
            result = subprocess.run(["lake", "env", "lean", "--run", "scripts/LeanOutputs.lean",
                                     str(root)], cwd=lo.ROOT, input="AnonymousInstance\n",
                                    text=True, capture_output=True, check=True)
            constants = {row["n"]: row for line in result.stdout.splitlines()
                         if "n" in (row := json.loads(line))}
            found = command.private_tidy_declarations(constants, lambda _: lo.Source(src))
            self.assertEqual(len(found["AnonymousInstance"]), 3)
            self.assertTrue(any("instProbeFact" in row["name"] for row in found["AnonymousInstance"]))

    def test_classic_and_split_private_metadata_and_incomplete_split_rejection(self):
        with tempfile.TemporaryDirectory(prefix="tidy-usage-native-") as directory:
            root = pathlib.Path(directory)
            for module, header in (("Classic", ""), ("Split", "module\n@[expose] public section\n")):
                src = root / (module + ".lean")
                src.write_text(header + "def ComputableTidilyProbe (_ : Nat) : Prop := True\n"
                               "private theorem hidden : ComputableTidilyProbe 0 := by trivial\n")
                subprocess.run(["lake", "env", "lean", "-R", str(root), str(src), "-o",
                                str(root / (module + ".olean")), "-i",
                                str(root / (module + ".ilean"))], cwd=lo.ROOT, check=True,
                               capture_output=True, text=True)
            cmd = ["lake", "env", "lean", "--run", "scripts/LeanOutputs.lean", str(root)]
            result = subprocess.run(cmd, cwd=lo.ROOT, input="Classic\nSplit\n", text=True,
                                    capture_output=True, check=True)
            rows = [json.loads(line) for line in result.stdout.splitlines()]
            hidden = [r for r in rows if r.get("n", "").endswith(".hidden")]
            self.assertEqual({r["m"] for r in hidden}, {"Classic", "Split"})
            self.assertTrue(all(r["tidy"] and r["r"] for r in hidden))
            (root / "Split.olean.server").unlink()
            failure = subprocess.run(cmd, cwd=lo.ROOT, input="Split\n", text=True,
                                     capture_output=True)
            self.assertNotEqual(failure.returncode, 0)
            self.assertIn("incomplete split module outputs", failure.stderr)
            # Both missing parts must not be misread as a valid classic module either.
            (root / "Split.olean.private").unlink()
            failure = subprocess.run(cmd, cwd=lo.ROOT, input="Split\n", text=True,
                                     capture_output=True)
            self.assertNotEqual(failure.returncode, 0)
            self.assertIn("incomplete split module outputs", failure.stderr)


if __name__ == "__main__":
    unittest.main()
