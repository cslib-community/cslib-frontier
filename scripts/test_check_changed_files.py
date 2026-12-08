"""Unit tests for scripts/check_changed_files.py."""

from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_changed_files as c  # noqa: E402

MODULE = """module
-- upstream: candidate

/-!
# Demo

## Main definitions

* `Demo.thing`: a definition.
* `Demo.Thing.field`, `privateHelper`: a field and a private helper.
* `demo_tactic`, `fun_prop`: a tactic this library declares and an upstream one.
* `Qᶜ`, `thing_*`, `a ≤ b`: notation and patterns are not checked; `notChecked` follows a colon.

## Main results

* `thing_spec`: by its last components.
"""


def ilean(module: str, decls: list[str], references: list[str] = ()) -> dict:
    return {"module": module, "decls": {name: [] for name in decls}, "directImports": [],
            "references": {json.dumps({"c": {"m": module, "n": name}}): {}
                           for name in references}}


ILEANS = {
    "CslibFrontier.Demo": ilean("CslibFrontier.Demo",
                             ["Demo.thing", "Demo.thing_spec",
                              "_private.Complexity.Demo.0.Demo.privateHelper"],
                             ["Demo.Thing.field"]),
}


class DocNameTests(unittest.TestCase):
    def check(self, text: str, ileans: dict = ILEANS) -> list[str]:
        syntax = c.syntax_names('syntax (name := demoTactic) "demo_tactic" : tactic\n')
        return c.unresolved_doc_names("CslibFrontier/Demo.lean", text, c.known_names(ileans), syntax)

    def test_listed_names_resolve(self) -> None:
        self.assertEqual(self.check(MODULE + "-/\n"), [])

    def test_module_doc_examples_in_literals_and_comments_are_ignored(self) -> None:
        doc = "/-!\n## Main results\n\n* `Missing.example`: example only.\n-/"
        for text in (f'def text := "{doc}"\n', f'def text := r##"{doc}"##\n',
                     "/- Example:\n" + doc + "\n-/\n",
                     "-- " + doc.replace("\n", "\n-- ") + "\n"):
            with self.subTest(text=text):
                self.assertEqual(self.check(text), [])

    def test_module_doc_names_after_nested_comments_are_checked(self) -> None:
        text = ("/-!\n# Demo\n/- Outer /- nested -/ comment -/\n\n"
                "## Main results\n\n* `Missing.actual`: must be checked.\n-/\n")
        self.assertEqual(self.check(text), [
            "CslibFrontier/Demo.lean:7: `Missing.actual` is listed in a \"Main …\" section of the "
            "module docstring but names no declaration"])

    def test_declaration_docstrings_are_not_module_docs(self) -> None:
        text = ("/-!\n## Main results\n\n* `thing_spec`: a real module entry.\n-/\n"
                "/--\n## Main results\n\n* `Missing.example`: a declaration's example.\n-/\n"
                "theorem exampleTheorem : True := trivial\n")
        self.assertEqual(c.listed_identifiers(text), ["thing_spec"])
        self.assertEqual(self.check(text), [])

    def test_missing_name_is_reported_once_with_its_line(self) -> None:
        text = MODULE + "\n## Main statements\n\n* `Demo.renamed`, `renamed`: gone.\n-/\n"
        self.assertEqual(self.check(text.replace("`renamed`", "`Demo.renamed`")), [
            "CslibFrontier/Demo.lean:20: `Demo.renamed` is listed in a \"Main …\" section of the "
            "module docstring but names no declaration"])

    def test_suffix_must_end_on_a_component_boundary(self) -> None:
        self.assertEqual(len(self.check("/-!\n## Main results\n\n* `ing_spec`: x\n-/\n")), 1)
        self.assertEqual(len(self.check("/-!\n## Main results\n\n* `Other.thing`: x\n-/\n")), 1)

    def test_other_sections_and_descriptions_are_not_checked(self) -> None:
        text = "/-!\n## Implementation notes\n\n* `missing`: x\n\nSee `missing` too.\n-/\n"
        self.assertEqual(self.check(text), [])

    def test_listed_names(self) -> None:
        doc = """
# Title

Mentions `Ignored.name` in prose.

## Main definitions

* `Foo.bar`, `Foo.baz`: two things, related to `NotListed`.
* `Long.first`,
  `Long.second`: a bullet continued on the next line.
* `.relative`: a name relative to the previous one.
* `u ≼ v` is notation, not a name.

## Main results

* `Foo.bar_spec`
* ``double_backtick``, `` padded_double ``, ``.dot_double``: multi-backtick spans.
* ``colon:inside``, ``a `b` c``: colon and inner backtick stay inside the span.

## References
* `Not.a.result`: references are not listed.
"""
        self.assertEqual(c.listed_names(doc), [
            "Foo.bar", "Foo.baz", "Long.first", "Long.second", "relative", "Foo.bar_spec",
            "double_backtick", "padded_double", "dot_double"])

    def test_listed_names_is_linear_on_adversarial_backticks(self) -> None:
        doc = "## Main results\n\n* " + ("` " * 1000) + "``real_name``: ok\n"
        t0 = time.monotonic()
        self.assertEqual(c.listed_names(doc), ["real_name"])
        self.assertLess(time.monotonic() - t0, 0.5)

    def test_unresolved_doc_names_reports_exact_line_for_dot_and_double_backticks(self) -> None:
        text = (
            "module\n-- upstream: candidate\n\n"
            "/-!\n# Demo\n\n## Main results\n\n"
            "* `.missing_rel`: dot-prefixed name.\n"
            "* ``missing_dbl``: double-backticked name.\n"
            "* `` .missing_pad ``: padded dot-prefixed double-backticked name.\n"
            "-/\n"
        )
        errors = self.check(text)
        self.assertEqual(errors, [
            "CslibFrontier/Demo.lean:9: `missing_rel` is listed in a \"Main …\" section of the "
            "module docstring but names no declaration",
            "CslibFrontier/Demo.lean:10: `missing_dbl` is listed in a \"Main …\" section of the "
            "module docstring but names no declaration",
            "CslibFrontier/Demo.lean:11: `missing_pad` is listed in a \"Main …\" section of the "
            "module docstring but names no declaration",
        ])

    def test_syntax_names(self) -> None:
        text = ('syntax (name := foSimp) "fo_simp" (simpArgs)? : tactic\n'
                'scoped macro "ppt " : tactic => `(tactic| rfl)\n'
                '@[inherit_doc] local elab "x_y" : term => pure default\n'
                'public syntax "pub_syn" : tactic\n'
                'public scoped macro "pub_mac" : tactic => `(tactic| rfl)\n'
                'public meta elab "pub_elab" : tactic => pure ()\n'
                'syntax (name := multiLine)\n  "multi_line_tac" : tactic\n'
                'public declare_aesop_rule_sets [PolyTime, PPT]\n'
                'public register_simp_attr fo_realize\n'
                '  syntax "indented" : tactic\n'
                '-- syntax "line_comment_tac" : tactic\n'
                '/- macro "block_comment_tac" : tactic => `(tactic| rfl)\n'
                'declare_aesop_rule_sets [CommentRule]\n'
                'register_simp_attr comment_attr -/\n'
                'def rawExample := r#"\nsyntax "raw_str_tac" : tactic\n'
                'register_simp_attr raw_str_attr\n"#\n')
        self.assertEqual(c.syntax_names(text),
                         {"fo_simp", "ppt", "x_y", "pub_syn", "pub_mac", "pub_elab",
                          "multi_line_tac", "PolyTime", "PPT", "fo_realize"})

    def test_identifiers(self) -> None:
        for name in ("a.b", "α_1'", "ℓ₂", "Nat.«term_+_»", "x!?"):
            self.assertTrue(c.NAME.fullmatch(name), name)
        for name in ("Qᶜ", "foo_*", "a ≤ b", "1x", "λ"):
            self.assertFalse(c.NAME.fullmatch(name), name)

    def test_ileans_load_only_when_a_listed_name_needs_them(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier/Plain.lean").write_text("/-! # No lists -/\n")
            (root / "CslibFrontier/Demo.lean").write_text(MODULE + "-/\n")

            def unavailable() -> dict:
                raise AssertionError("loaded build outputs")
            self.assertEqual(c.check_doc_names(root, ["CslibFrontier/Plain.lean"], unavailable), [])
            errors = c.check_doc_names(root, ["CslibFrontier/Demo.lean"], lambda: ILEANS)
            self.assertEqual(errors, ["CslibFrontier/Demo.lean:11: `demo_tactic` is listed in a "
                                      "\"Main …\" section of the module docstring but names no "
                                      "declaration"])


class RestatementTests(unittest.TestCase):
    HEADER = "import CslibFrontier.Demo\n\nnamespace DemoTests\n\n"

    def test_restatements_only_fail(self) -> None:
        text = self.HEADER + ("/-- doc -/\nexample (n : Nat) : n = n := @Demo.self_eq\n"
                              "example := @Demo.thing  -- comment\n"
                              "example : True := by exact Demo.thing_spec\n"
                              "example (h : Nat := 0) :\n    True :=\n  Demo.thing_spec\n")
        self.assertTrue(c.restatement_only(text))

    def test_a_concrete_example_passes(self) -> None:
        for body in ("Demo.thing 3", "by decide", "⟨trivial, trivial⟩", "by\n  exact foo\n  rfl",
                     "rfl", "@rfl", "by exact trivial"):
            with self.subTest(body=body):
                text = self.HEADER + f"example := @Demo.thing\nexample : P := {body}\n"
                self.assertFalse(c.restatement_only(text))

    def test_where_and_equation_examples_are_not_restatements(self) -> None:
        self.assertFalse(c.restatement_only(self.HEADER + "example : Foo where\n  x := y\n"))
        self.assertFalse(c.restatement_only(self.HEADER + "example : Nat → Nat\n  | n => n\n"))

    def test_files_without_examples_pass(self) -> None:
        self.assertFalse(c.restatement_only(self.HEADER + "theorem t : True := trivial\n"))


class ExposeSectionTests(unittest.TestCase):
    HEADER = "module\n-- upstream: candidate\n\npublic import CslibFrontier.Init\n\n"

    def test_a_section_without_definitions_fails(self) -> None:
        for header in ("@[expose] public section", "@[expose] public noncomputable section",
                       "@[expose] section Inner", "  @[expose] public meta section"):
            with self.subTest(header=header):
                text = self.HEADER + header + "\n\ntheorem t : True := trivial\n"
                self.assertEqual(c.noop_expose_sections(text), [6])

    def test_every_header_is_reported(self) -> None:
        text = (self.HEADER + "@[expose] public section\n\ntheorem t : True := trivial\n\nend\n\n"
                "@[expose] public section\n\nlemma u : True := trivial\n")
        self.assertEqual(c.noop_expose_sections(text), [6, 12])

    def test_a_public_definition_inside_the_section_keeps_the_header(self) -> None:
        for decl in ("def f := 1", "noncomputable def f := 1", "partial def f : Nat := f",
                     "protected def f := 1", "abbrev T := Nat",
                     "instance : Inhabited Nat := ⟨0⟩", "structure S where\n  x : Nat",
                     "class C where\n  x : Nat", "inductive I | a", "opaque o : Nat",
                     "irreducible_def f := 1", "alias g := Nat.succ",
                     "notation \"ω\" => 1", "deriving instance Repr for S",
                     "macro \"go\" : tactic => `(tactic| rfl)",
                     "syntax \"my_tac\" : tactic", "elab \"my_elab\" : tactic => pure ()",
                     "register_simp_attr my_simps", "declare_aesop_rule_sets [MyRule]",
                     "enc_structure encS : S where\n  x : encUnary",
                     "@[simp [a]] noncomputable def f := 1",
                     "open Classical in noncomputable def f := 1",
                     "mutual\n  private def a := 1\n  def b := a\nend",
                     "namespace Inner\ndef f := 1\nend Inner",
                     "#eval 1"):
            with self.subTest(decl=decl):
                text = self.HEADER + "@[expose] public section\n\n" + decl + "\n\nend\n"
                self.assertEqual(c.noop_expose_sections(text), [])

    def test_definitions_outside_private_and_non_defining_tokens_still_fail(self) -> None:
        cases = (
            ("def before section", "def before := 1\n\n@[expose] public section\n\ntheorem t : True := trivial\nend\n", [8]),
            ("def after section", "@[expose] public section\n\ntheorem t : True := trivial\nend\n\ndef after := 1\n", [6]),
            ("private def inside", "@[expose] public section\n\nprivate noncomputable def f := 1\ntheorem t : True := trivial\n", [6]),
            ("private mutual inside", "@[expose] public section\n\nmutual\n  private def a := 1\n  private def b := a\nend\n", [6]),
            ("meta import", "public meta import Lean\n\n@[expose] public section\n\ntheorem t : True := trivial\n", [8]),
            ("meta binder", "@[expose] public section\n\ntheorem t (meta : Nat) : meta = meta := rfl\n", [6]),
            ("partial binder", "@[expose] public section\n\ntheorem t (partial : Nat) : partial = partial := rfl\n", [6]),
            ("export command", "@[expose] public section\n\nexport Nat (succ)\ntheorem t : True := trivial\n", [6]),
            ("attribute local instance", "@[expose] public section\n\nattribute [local instance] foo\ntheorem t : True := trivial\n", [6]),
            ("theorem with where", "@[expose] public section\n\ntheorem t : True := h\nwhere\n  h : True := trivial\n", [6]),
            ("theorem with termination_by", "@[expose] public section\n\ntheorem t : ∀ n : Nat, n = n\n  | n => rfl\ntermination_by n => n\n", [6]),
        )
        for label, body, expected in cases:
            with self.subTest(label=label):
                self.assertEqual(c.noop_expose_sections(self.HEADER + body), expected)

    def test_section_and_namespace_nesting_scopes_expose_accurately(self) -> None:
        text = (
            self.HEADER
            + "@[expose] public section\n"      # line 6: has def f -> ok
            + "def f := 1\n"
            + "end\n"
            + "@[expose] public section\n"      # line 9: only theorem inside nested namespace -> noop
            + "namespace A.B\n"
            + "theorem t : True := trivial\n"
            + "end B\n"
            + "lemma u : True := trivial\n"
            + "end A\n"
            + "end\n"
            + "public section\n"
            + "def g := 2\n"
            + "end\n"
            + "@[expose] public section\n"      # line 19: only private def -> noop
            + "private def h := 3\n"
            + "end\n"
        )
        self.assertEqual(c.noop_expose_sections(text), [9, 19])

    def test_prefix_commands_indented_decls_and_multiline_headers_in_expose_sections(self) -> None:
        valid_cases = (
            ("open in mutual before def",
             "@[expose] public section\nopen Nat in mutual\n  theorem t : True := trivial\nend\n"
             "def f : Nat := 1\nend\n"),
            ("set_option in section before def",
             "@[expose] public section\nset_option pp.all true in section\n"
             "  theorem t : True := trivial\nend\ndef f : Nat := 1\nend\n"),
            ("indented namespace after theorem",
             "@[expose] public section\ntheorem t : True := trivial\n  namespace Inner\n"
             "    def f : Nat := 1\n  end Inner\nend\n"),
            ("indented def after theorem",
             "@[expose] public section\ntheorem t : True := trivial\n  def f : Nat := 1\nend\n"),
            ("indented mutual after theorem",
             "@[expose] public section\ntheorem t : True := trivial\n  mutual\n"
             "    def f : Nat := 1\n  end\nend\n"),
            ("multiline attr with def on closing line",
             "@[expose] public section\n@[simp,\n  inline] def f : Nat := 1\nend\n"),
            ("multiline open in with def on in line",
             "@[expose] public section\nopen Nat\n  List in def f : Nat := 1\nend\n"),
            ("indented multiline open in after theorem",
             "@[expose] public section\ntheorem t : True := trivial\n  open Nat\n"
             "    List in def f : Nat := 1\nend\n"),
            ("guillemet section name",
             "@[expose] public section\nsection «Foo.»\ntheorem t : True := trivial\n"
             "end «Foo.»\ndef f : Nat := 1\nend\n"),
        )
        for label, body in valid_cases:
            with self.subTest(label=label):
                self.assertEqual(c.noop_expose_sections(self.HEADER + body), [])

        # Symmetrically, `open ... in @[expose] public section` and multiline `@[expose]` without
        # definitions must still be caught, and proof continuations like `prefix` must not hide it.
        noop_cases = (
            ("open in expose section",
             "open Nat in @[expose] public section\ntheorem t : True := trivial\nend\n", [6]),
            ("multiline expose attr",
             "@[simp,\n  expose] public section\ntheorem t : True := trivial\nend\n", [7]),
            ("theorem continuation starting with prefix",
             "@[expose] public section\ntheorem t (prefix : List Nat) :\n"
             "    prefix ++ [] = prefix := by\n  simp\nend\n", [6]),
        )
        for label, body, expected in noop_cases:
            with self.subTest(label=label):
                self.assertEqual(c.noop_expose_sections(self.HEADER + body), expected)

        # Linear-time safety on adversarial multiline attributes, prefixes, and guillemets.
        adversarial = (
            "@[expose] public section\n"
            + "@[" + "[" * 2000 + "\n"
            + "open " + "Nat " * 1000 + "\n"
            + "section " + "«" * 2000 + "\n"
            + "theorem t : True := trivial\nend\n"
        )
        t0 = time.monotonic()
        c.noop_expose_sections(adversarial)
        self.assertLess(time.monotonic() - t0, 0.5)

    def test_comments_strings_and_identifiers_are_not_definitions(self) -> None:
        body = ("/-- See `def f`, an `instance`. -/\ntheorem foo_def : True := trivial\n"
                "-- def g := 1\ntheorem t : \"def\" = \"def\" := rfl\n"
                "theorem u : True := Foo.def.elim (definedness := trivial)\n")
        text = self.HEADER + "@[expose] public section\n\n" + body
        self.assertEqual(c.noop_expose_sections(text), [6])

    def test_plain_sections_pass(self) -> None:
        self.assertEqual(c.noop_expose_sections(
            self.HEADER + "public section\n\ntheorem t : True := trivial\n"), [])


class ChangedFileTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.write("CslibFrontier/Old.lean", "/-! # Old\n\n## Main results\n\n* `gone`: x\n-/\n")
        self.write("CslibFrontier/Kept.lean", "def kept := 1\n")
        self.write("CslibFrontierTests/Old.lean", "example := @kept\n")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def git(self, *args: str) -> str:
        env = {
            **os.environ,
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
        }
        if args and args[0] == "commit":
            args = ("-c", "commit.gpgsign=false", *args)
        return subprocess.check_output(["git", *args], cwd=self.root, text=True, env=env)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def run_main(self, *flags: str) -> tuple[int, str]:
        import contextlib
        import io
        err, self.out = io.StringIO(), io.StringIO()
        with contextlib.redirect_stderr(err), contextlib.redirect_stdout(self.out):
            code = c.main(list(flags or ["--no-build-check"]), root=self.root)
        return code, err.getvalue()

    def test_source_only_runs_the_source_lints_without_build_outputs(self) -> None:
        # A missing "Main" name would need `.ilean` outputs; the source-only run must not load them.
        self.write("CslibFrontier/Kept.lean",
                   "/-! # Kept\n\n## Main results\n\n* `missing`: x\n-/\n"
                   "@[expose] public section\n\ntheorem t : True := trivial\n")
        self.write("CslibFrontierTests/New.lean",
                   "module\n-- upstream: local-only (tests)\n\nexample := @kept\n")
        with mock.patch.object(c.lo, "check_outputs", side_effect=AssertionError("build read")):
            code, err = self.run_main("--source-only")
        self.assertEqual(code, 1)
        self.assertEqual(err.count("ERROR"), 2)
        self.assertIn("CslibFrontier/Kept.lean:7: this `@[expose]` section", err)
        self.assertIn("CslibFrontierTests/New.lean: every example only restates", err)
        self.assertIn("Skipped the module-doc name lint", self.out.getvalue())
        self.write("CslibFrontier/Kept.lean", "def kept := 1\n")
        self.write("CslibFrontierTests/New.lean",
                   "module\n-- upstream: local-only (tests)\n\nexample : kept = 1 := rfl\n")
        self.assertEqual(self.run_main("--source-only"), (0, ""))
        self.assertIn("Changed-file source lints passed", self.out.getvalue())
        self.assertIn("Skipped the module-doc name lint", self.out.getvalue())
        with self.assertRaises(SystemExit):
            self.run_main("--source-only", "--no-build-check")

    def test_only_added_and_modified_files_are_checked(self) -> None:
        self.write("CslibFrontier/Kept.lean", "def kept := 2\n")
        self.write("CslibFrontierTests/New.lean",
                   "module\n-- upstream: local-only (tests)\n\nexample := @kept\n")
        self.git("add", "CslibFrontierTests/New.lean")
        self.git("commit", "-qm", "change")
        self.write("CslibFrontierTests/Untracked.lean",
                   "module\n-- upstream: local-only (tests)\n\nexample : True := trivial\n")
        self.git("checkout", "-q", "-b", "side")
        (self.root / "CslibFrontier/Old.lean").unlink()
        self.assertEqual(c.changed_files(self.root, "origin/main"),
                         (["CslibFrontierTests/New.lean", "CslibFrontierTests/Untracked.lean"],
                          ["CslibFrontier/Kept.lean"]))
        code, err = self.run_main()
        self.assertEqual(code, 1)
        self.assertEqual(err.count("ERROR"), 1)
        self.assertIn("ERROR: CslibFrontierTests/New.lean: every example only restates", err)

    def test_new_test_requires_module_and_local_only_marker(self) -> None:
        # Missing `module` header.
        self.write("CslibFrontierTests/NoModule.lean",
                   "-- upstream: local-only (tests)\n\nexample : True := trivial\n")
        code, err = self.run_main("--source-only")
        self.assertEqual(code, 1)
        self.assertEqual(err.count("ERROR"), 1)
        self.assertIn("CslibFrontierTests/NoModule.lean: new test file must start with a "
                      "`module` header", err)
        self.assertIn("-- module: exempt (<reason>)", err)
        (self.root / "CslibFrontierTests/NoModule.lean").unlink()

        # Valid `-- module: exempt (<reason>)` opt-out passes without `module`.
        self.write("CslibFrontierTests/ExemptModule.lean",
                   "-- module: exempt (axiom audit)\n"
                   "-- upstream: local-only (tests)\n\nexample : True := trivial\n")
        self.assertEqual(self.run_main("--source-only"), (0, ""))
        (self.root / "CslibFrontierTests/ExemptModule.lean").unlink()

        # Bare `-- module: exempt`, empty reason, block comment, string literal, and trailing
        # comment do not satisfy the opt-out.
        for bad_opt in (
            "-- module: exempt\n",
            "-- module: exempt ()\n",
            "-- module: exempt (   )\n",
            "/- -- module: exempt (axiom audit) -/\n",
            'def s := "-- module: exempt (axiom audit)"\n',
            "example : True := trivial -- module: exempt (axiom audit)\n",
        ):
            with self.subTest(bad_opt=bad_opt):
                self.write("CslibFrontierTests/BadExempt.lean",
                           "-- upstream: local-only (tests)\n" + bad_opt
                           + "\nexample : True := trivial\n")
                code, err = self.run_main("--source-only")
                self.assertEqual(code, 1)
                self.assertEqual(err.count("ERROR"), 1)
                self.assertIn("must start with a `module` header", err)
        (self.root / "CslibFrontierTests/BadExempt.lean").unlink()

        # Missing `-- upstream:` marker.
        self.write("CslibFrontierTests/NoMarker.lean", "module\n\nexample : True := trivial\n")
        code, err = self.run_main("--source-only")
        self.assertEqual(code, 1)
        self.assertEqual(err.count("ERROR"), 1)
        self.assertIn("CslibFrontierTests/NoMarker.lean: new test file is missing a standalone "
                      "`-- upstream: local-only (<reason>)` marker", err)
        (self.root / "CslibFrontierTests/NoMarker.lean").unlink()

        # Invalid `-- upstream:` markers (`candidate`, bare `local-only`, empty/whitespace reason).
        for bad in ("candidate", "local-only", "local-only ()", "local-only (   )"):
            with self.subTest(bad=bad):
                self.write("CslibFrontierTests/BadMarker.lean",
                           f"module\n-- upstream: {bad}\n\nexample : True := trivial\n")
                code, err = self.run_main("--source-only")
                self.assertEqual(code, 1)
                self.assertEqual(err.count("ERROR"), 1)
                self.assertIn(f"invalid `-- upstream: {bad}` marker", err)
                self.assertIn("-- upstream: local-only (tests)", err)
        (self.root / "CslibFrontierTests/BadMarker.lean").unlink()

        # Valid `module` + `local-only (<reason>)` under both test roots passes.
        self.write("CslibFrontierTests/Good.lean",
                   "module\n-- upstream: local-only (tests)\n\nexample : True := trivial\n")
        self.write("CslibFrontierKiCadTests/Good.lean",
                   "module\n-- upstream: local-only (kicad tests)\n\nexample : True := trivial\n")
        self.assertEqual(self.run_main("--source-only"), (0, ""))

        # Ambiguous header falls back cleanly to anchored check at the start of masked syntax.
        self.assertTrue(c.has_module_header("\tmodule\nimport CslibFrontier.Demo\n"))
        self.assertFalse(c.has_module_header("\timport CslibFrontier.Demo\n"))
        self.assertFalse(c.has_module_header(
            "\timport CslibFrontier.Demo\n\nstructure S where\n  module : Nat\n"
        ))
        self.assertFalse(c.has_module_header("\timport CslibFrontier.Demo\n\nmodule\n"))

    def test_modified_preexisting_test_is_not_flagged_for_module_or_upstream(self) -> None:
        self.write("CslibFrontierTests/Old.lean", "example : 1 + 1 = 2 := rfl\n")
        self.assertEqual(self.run_main("--source-only"), (0, ""))
        self.assertEqual(self.run_main(), (0, ""))

    def test_only_changed_files_get_the_expose_lint(self) -> None:
        noop = "@[expose] public section\n\ntheorem t : True := trivial\n"
        self.write("CslibFrontier/Untouched.lean", noop)
        self.git("add", ".")
        self.git("commit", "-qm", "untouched no-op header")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("CslibFrontier/Kept.lean", noop)
        code, err = self.run_main()
        self.assertEqual(code, 1)
        self.assertEqual(err.count("ERROR"), 1)
        self.assertIn("ERROR: CslibFrontier/Kept.lean:1: this `@[expose]` section has no", err)

    def test_base_without_merge_base_is_compared_directly(self) -> None:
        self.git("checkout", "-q", "--orphan", "unrelated")
        self.write("CslibFrontierTests/Old.lean", "example : 1 + 1 = 2 := rfl\n")
        self.git("add", ".")
        self.git("commit", "-qm", "unrelated")
        self.assertEqual(c.changed_files(self.root, "origin/main"),
                         ([], ["CslibFrontierTests/Old.lean"]))


if __name__ == "__main__":
    unittest.main()
