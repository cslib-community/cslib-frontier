"""Unit tests for `scripts/frontier_lint.py` and compiled `frontier_lint` (`scripts/FrontierLint.lean`)."""

from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import frontier_lint as fl  # noqa: E402


class WrapperUnitTests(unittest.TestCase):
    """Pure-Python tests that always run in `source-checks` without Lean."""

    def test_parse_added_diff_handles_hunks_deletions_and_quotes(self) -> None:
        diff = "\n".join([
            "diff --git a/CslibFrontier/A.lean b/CslibFrontier/A.lean",
            "--- a/CslibFrontier/A.lean",
            "+++ b/CslibFrontier/A.lean",
            "@@ -10,0 +11,3 @@",
            "+line 11",
            "+diff --git a/Fake.lean b/Fake.lean",
            "+line 13",
            "@@ -20,2 +23,0 @@",
            "-deleted only",
            "@@ -30 +31 @@",
            "-old",
            "+new",
            "diff --git \"a/CslibFrontier/B.lean\" \"b/CslibFrontier/B.lean\"",
            "--- \"a/CslibFrontier/B.lean\"",
            "+++ \"b/CslibFrontier/B.lean\"\r",
            "@@ -1,0 +5,2 @@",
            "+x",
            "+y",
            "diff --git a/CslibFrontier/Deleted.lean b/CslibFrontier/Deleted.lean",
            "--- a/CslibFrontier/Deleted.lean",
            "+++ /dev/null",
            "@@ -1,2 +0,0 @@",
            "-gone",
            "diff --git a/CslibFrontier/Timed.lean b/CslibFrontier/Timed.lean",
            "--- a/CslibFrontier/Timed.lean\t2026-12-09 00:00:00",
            "+++ b/CslibFrontier/Timed.lean\t2026-12-10 00:00:00",
            "@@ -1,0 +2,1 @@",
            "+ok",
            "diff --git \"a/CslibFrontier/\\316\\261.lean\" \"b/CslibFrontier/\\316\\261.lean\"",
            "--- \"a/CslibFrontier/\\316\\261.lean\"",
            "+++ \"b/CslibFrontier/\\316\\261.lean\"\t2026-12-10 00:00:00",
            "@@ -1,0 +3,1 @@",
            "+alpha",
        ])
        self.assertEqual(
            fl.parse_added_diff(diff),
            {
                "CslibFrontier/A.lean": [(11, 13), (31, 31)],
                "CslibFrontier/B.lean": [(5, 6)],
                "CslibFrontier/Timed.lean": [(2, 2)],
                "CslibFrontier/α.lean": [(3, 3)],
            },
        )

    def test_run_binary_parses_jsonl_ignoring_lake_chatter(self) -> None:
        fake_stdout = "\n".join([
            "info: building frontier_lint...",
            json.dumps({"rule": "tactic-mode-def", "path": "CslibFrontier/A.lean", "line": 4, "message": "m"}),
            "Build completed successfully.",
            json.dumps({"summary": True, "scanned": 1, "extraModUses": 0, "missing": [], "incomplete": []}),
        ]) + "\n"
        fake_proc = subprocess.CompletedProcess(["frontier_lint"], 0, stdout=fake_stdout, stderr="")
        with mock.patch.object(fl.subprocess, "run", return_value=fake_proc):
            rows = fl.run_binary(fl.ROOT, "tactics", fl.ROOT / ".lake/build/lib/lean", scan_all=True, stdin_text="")
        self.assertEqual(len(rows), 2)
        self.assertEqual(rows[0]["rule"], "tactic-mode-def")
        self.assertTrue(rows[1]["summary"])

    def test_format_stdin_sorts_and_encodes_ranges(self) -> None:
        text = fl.format_stdin({
            "CslibFrontier/B/C.lean": [(4, 6), (10, 10)],
            "CslibFrontier/A.lean": None,
        })
        self.assertEqual(
            text,
            "CslibFrontier.A\t*\nCslibFrontier.B.C\t4-6,10-10\n",
        )

    def test_format_markdown_and_annotations(self) -> None:
        empty = fl.format_markdown([], 3, 20)
        self.assertIn("No tactic-adoption or hygiene findings across 3 file(s) scanned.", empty)

        fs = [
            fl.Finding("polytime-bypass", "CslibFrontier/A.lean", 12, "msg 1"),
            fl.Finding("polytime-bypass", "CslibFrontier/A.lean", 30, "msg 2"),
            fl.Finding("tactic-mode-def", "CslibFrontier/B.lean", 5, "msg\n3"),
        ]
        md = fl.format_markdown(fs, 2, 2, report_mode=True, incomplete=["CslibFrontier.C: missing"])
        self.assertIn("3 advisory finding(s) across 2 file(s) scanned", md)
        self.assertIn("Showing first 2.", md)
        self.assertIn("| `polytime-bypass` | 2 |", md)
        self.assertIn("| `tactic-mode-def` | 1 |", md)
        self.assertIn("Incomplete coverage (1 file(s) not fully scanned)", md)

        anns = fl.format_annotations(fs, 2, incomplete=["CslibFrontier.C: missing"])
        self.assertEqual(len(anns), 3)
        self.assertTrue(anns[0].startswith("::notice file=CslibFrontier/A.lean,line=12,"))
        self.assertTrue(anns[2].startswith("::warning title=Tactic adoption (incomplete coverage)::"))
        self.assertEqual(fl.format_annotations(fs, 0, incomplete=["x"]), [])

    def test_publish_deduplicates_and_main_is_advisory_on_missing_build(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-unit-") as tmp:
            root = pathlib.Path(tmp)
            summary = root / "summary.md"
            buf = io.StringIO()
            old_env = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary)
            try:
                with contextlib.redirect_stdout(buf):
                    rc = fl.main([
                        "tactics", "--all", "--github",
                        "--root", str(root), "--lib-dir", str(root / "missing-lib"),
                        "--summary-file", str(summary),
                    ])
            finally:
                if old_env is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_env
            self.assertEqual(rc, 0)
            written = summary.read_text(encoding="utf-8")
            self.assertEqual(written.count("skipped: no build outputs"), 1)
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as ctx:
                    fl.build_parser().parse_args(["tactics", "--summary-out", str(summary)])
                self.assertEqual(ctx.exception.code, 2)

    def test_cslib_tactic_modules_classified_in_frontier_lint(self) -> None:
        """Every `CslibFrontier/Tactic/**/*.lean` module is classified in `FrontierLint.lean`."""
        tactic_dir = fl.ROOT / "CslibFrontier" / "Tactic"
        if not tactic_dir.is_dir():
            return
        lean_src = (fl.ROOT / "scripts" / "FrontierLint.lean").read_text(encoding="utf-8")
        # Extract quoted tactic names from `def cslibPureTactics` and `++ [\`CslibFrontier.Tactic.*]`.
        start = lean_src.index("def cslibPureTactics")
        end = lean_src.index("def cslibTacticInitCompanion", start)
        block = lean_src[start:end]
        import re
        list_part = block[:block.index("].map")]
        pure = set(re.findall(r'"([A-Za-z0-9_.]+)"', list_part))
        pure.update(re.findall(r"`CslibFrontier\.Tactic\.([A-Za-z0-9_.]+)", block))
        non_pure = {
            "BindChain", "CertificatePreparation", "FailureNote",
            "KernelExplain", "PositivityLemma", "WramOmega.Prove",
        }
        self.assertEqual(pure & non_pure, set())
        for tac in pure | non_pure:
            self.assertTrue((tactic_dir / (tac.replace(".", "/") + ".lean")).is_file(), tac)
        disk = {
            str(p.relative_to(tactic_dir).with_suffix("")).replace("/", ".")
            for p in tactic_dir.rglob("*.lean")
        }
        unclassified = sorted(m for m in disk if not m.endswith(".Init") and m not in pure and m not in non_pure)
        self.assertEqual(
            unclassified, [],
            "Unclassified CslibFrontier/Tactic/ module(s); add pure proof tactics to "
            "`cslibPureTactics` in scripts/FrontierLint.lean (or non-pure helpers to non_pure here).",
        )


@unittest.skipUnless(
    shutil.which("lake") and (fl.ROOT / ".lake/packages").is_dir(),
    "needs Lean and the repository's packages (CI runs this after the build)",
)
class CompiledFixtureTests(unittest.TestCase):
    """End-to-end tests compiling real Lean `module` fixtures and running `frontier_lint`."""

    @classmethod
    def setUpClass(cls) -> None:
        binary = fl.ROOT / ".lake/build/bin/frontier_lint"
        if not (binary.is_file() and os.access(binary, os.X_OK)):
            raise unittest.SkipTest("needs built `.lake/build/bin/frontier_lint` (`lake build @/frontier_lint`)")
        cls.binary = binary
        cls._tmp = tempfile.TemporaryDirectory(prefix="frontier-lint-fixtures-")
        cls.root = pathlib.Path(cls._tmp.name)
        cls.build = cls.root / "build"
        cls.lean_path = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=fl.ROOT, text=True
        ).strip()
        cls.env = {**os.environ, "LEAN_PATH": f"{cls.build}{os.pathsep}{cls.lean_path}"}
        cls._compile_fixtures()

    @classmethod
    def tearDownClass(cls) -> None:
        if hasattr(cls, "_tmp"):
            cls._tmp.cleanup()

    @classmethod
    def _compile(cls, rel_mod: str, source: str) -> None:
        src = cls.root / f"{rel_mod}.lean"
        out = cls.build / f"{rel_mod}.olean"
        ilean = cls.build / f"{rel_mod}.ilean"
        src.parent.mkdir(parents=True, exist_ok=True)
        out.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source, encoding="utf-8")
        proc = subprocess.run(
            ["lean", f"--root={cls.root}", "-o", str(out), "-i", str(ilean), str(src)],
            cwd=fl.ROOT, env=cls.env, capture_output=True, text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"lean failed on {rel_mod}:\n{proc.stdout}\n{proc.stderr}")

    @classmethod
    def _compile_fixtures(cls) -> None:
        # Fixture 1: Tier A (`foundations-mono-type`, `function-extend-handroll`, `eqvgen-induction`)
        # + Tier C (`tactic-mode-def`, `long-inline-def-by`).
        long_by_lines = "\n".join(f"    let v{i} := {i}" for i in range(31))
        cls._compile("CslibFrontier/Foundations/TierAFixture", f"""\
module
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Basic

public section

def badMono (X : Type) (x : X) : X := x

def goodPoly (X : Type*) (x : X) : X := x

-- mono-type: intentional fixture check
def annotatedMono (X : Type) (x : X) : X := x

private def privateMono (X : Type) (x : X) : X := x

def badTacticDef (n : Nat) : Nat := by
  exact n

def badClassicalDef (n : Nat) : Nat :=
  by
    classical
    exact n

abbrev okAbbrev (n : Nat) : Nat := by
  exact n

def okWhere (n : Nat) : Nat × Nat where
  fst := by exact n
  snd := n

def badDefaultParamDef (x : Nat := 0) : Nat := by
  exact x

def okAutoParamDef (n : Nat) (_h : n = n := by rfl) : Nat := n

def badLongHeaderDef
  (a0 : Nat)
  (a1 : Nat)
  (a2 : Nat)
  (a3 : Nat)
  (a4 : Nat)
  (a5 : Nat)
  (a6 : Nat)
  (a7 : Nat)
  (a8 : Nat)
  (a9 : Nat)
  (a10 : Nat) : Nat := by
  exact a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10

def isDoubleQuote (c : Char) : Bool := c == '"'

def badAfterQuoteChar (n : Nat) : Nat := by
  exact n

def longInlineDef (n : Nat) : Nat :=
  let a := (by
{long_by_lines}
    exact n + v0)
  a

meta section
def metaLongInline (n : Nat) : Nat :=
  let a := (by
{long_by_lines}
    exact n + v0)
  a
end

def longInlineAfterMeta (n : Nat) : Nat :=
  let a := (by
{long_by_lines}
    exact n + v0)
  a

open Classical in
noncomputable def badExtend {{α β γ : Type*}} (f : α → β) (g : α → γ) (d : γ) (y : β) : γ :=
  if h : ∃ x, f x = y then g (Classical.choose h) else d

open Classical in
noncomputable def badExtendDot {{α β γ : Type*}} (f : α → β) (g : α → γ) (d : γ) (y : β) : γ :=
  if h : ∃ x, f x = y then g h.choose else d

theorem goodExtend {{α β γ : Type*}} (f : α → β) (g : α → γ) (d : γ) (y : β) :
    Function.extend f g (fun _ => d) y = Function.extend f g (fun _ => d) y := by
  classical
  simp only [Function.extend_def]

theorem badEqvGen {{α : Type*}} {{r : α → α → Prop}} {{a b : α}}
    (h : Relation.EqvGen r a b) (hr : ∀ x y, r x y → x = y) : a = b :=
  Relation.EqvGen.rec hr (fun _ => rfl) (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ i1 i2 => i1.trans i2) h

end
""")

        # Fixture 2: Tier A (`public-tactic-import`, `junk-boundary-lemma`)
        # + Tier B (`finset-card-bypass`, `update-simp-bypass`, `compute-degree-bypass`, `polytime-bypass`)
        # + Tier C (`added-import-all`, `cast-linarith-bypass`).
        cls._compile("CslibFrontier/Demo/Stubs", """\
module
public import Init

public section

namespace Turing.MultiTapeTM
structure ComputableInPolyTime (n : Nat) : Prop where
  ok : True
theorem ComputableInPolyTime.comp (h : ComputableInPolyTime n) : ComputableInPolyTime n := h
theorem ComputableInPolyTime.prod (h : ComputableInPolyTime n) : ComputableInPolyTime n := h
theorem ComputableInPolyTime.fst : ComputableInPolyTime 0 := ⟨trivial⟩
structure PolyBounded (n : Nat) : Prop where
  ok : True
theorem PolyBounded.const : PolyBounded 0 := ⟨trivial⟩
theorem PolyBounded.self (h : PolyBounded n) : PolyBounded n := h
end Turing.MultiTapeTM

syntax "polytime" : tactic
macro_rules | `(tactic| polytime) => `(tactic| exact Turing.MultiTapeTM.ComputableInPolyTime.comp (Turing.MultiTapeTM.ComputableInPolyTime.prod Turing.MultiTapeTM.ComputableInPolyTime.fst))
syntax "growth_poly" : tactic
macro_rules | `(tactic| growth_poly) => `(tactic| trivial)

end
""")
        cls._compile("CslibFrontier/Demo/MixedFixture", """\
module
public import CslibFrontier.Demo.Stubs
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Function.Basic
import all Init.Data.Nat.Basic

public section

theorem useLinarith (x : Nat) : x ≤ x := by linarith

theorem badPolytime : Turing.MultiTapeTM.ComputableInPolyTime 0 := by
  exact Turing.MultiTapeTM.ComputableInPolyTime.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.prod Turing.MultiTapeTM.ComputableInPolyTime.fst)

theorem goodPolytime : Turing.MultiTapeTM.ComputableInPolyTime 0 := by polytime

theorem badJunkDiv (x : Rat) : x / 0 = 0 := by
  rw [div_zero]

theorem okZeroNamed (x : Rat) : x / 0 = 0 := by
  rw [div_zero]

theorem badCastLinarith (n : Nat) : ((n + 1 : Nat) : Rat) ≤ (n : Rat) + 2 := by
  push_cast; linarith

theorem okCastLinarithArgs (n : Nat) : ((n + 1 : Nat) : Rat) ≤ (n : Rat) + 2 := by
  push_cast [Nat.cast_add]; linarith

theorem badFinsetCard {α : Type*} [DecidableEq α] (s t : Finset α) (h : Disjoint s t)
    (hs : s.card = 2) (ht : t.card = 3) : (s ∪ t).card ≤ 5 := by
  have h1 := Finset.card_union_of_disjoint h
  have h2 := Finset.card_le_card (Finset.subset_union_left (s₁ := s) (s₂ := t))
  omega

theorem badUpdateSimp (f : Nat → Nat) (a : Nat) (h1 : a ≠ 0) (h2 : a ≠ 1) (h3 : a ≠ 2) :
    Function.update (Function.update (Function.update f 0 10) 1 20) 2 30 a = f a := by
  rw [Function.update_of_ne h3]
  rw [Function.update_of_ne h2]
  rw [Function.update_of_ne h1]

end
""")

        # Fixture 3: Clean `import` + documented `import all` + `shake: keep`.
        cls._compile("CslibFrontier/Demo/CleanImports", """\
module
public import Mathlib.Tactic.Linarith -- shake: keep
-- Need private Nat helper for fixture.
import all Init.Data.Nat.Basic

public section
theorem okLin (x : Nat) : x ≤ x := by linarith
end
""")

        # Fixture 4: Verifies `Lean.extraModUses` decoding in `.olean.private` — using `ℕ` notation
        # provided transitively only by `public import Mathlib.Tactic.Linarith` records an exported
        # `extraModUse` (`Mathlib.Data.Nat.Notation`), suppressing `public-tactic-import`.
        cls._compile("CslibFrontier/Demo/ExtraModUseFixture", """\
module
public import Mathlib.Tactic.Linarith

public section
theorem okExtraUse (x : ℕ) : x ≤ x := by linarith
end
""")

        # Fixture 5: Prefix-sharing imports before flagged imports (exact token matching).
        cls._compile("CslibFrontier/Demo/PrefixImports", """\
module
public import Mathlib.Tactic.Linarith.Datatypes -- shake: keep
public import Mathlib.Tactic.Linarith
import all Init.Data.Nat.Basic -- reason for Basic
import all Init.Data.Nat

public section
theorem okPrefixLin (x : Nat) : x ≤ x := by linarith
end
""")

        # Fixture 6: One-line `theorem ... := by <tactic>` recognition vs `foo_by` non-match.
        cls._compile("CslibFrontier/Demo/OneLineTactics", """\
module
public import CslibFrontier.Demo.Stubs

public section
theorem oneLineGrowth : True := by growth_poly

theorem manualGrowthAfterOneLine : Turing.MultiTapeTM.PolyBounded 0 := by
  exact Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.const

theorem oneLineSemiPolytime : Turing.MultiTapeTM.ComputableInPolyTime 0 := by have _ := Turing.MultiTapeTM.ComputableInPolyTime.comp (Turing.MultiTapeTM.ComputableInPolyTime.prod Turing.MultiTapeTM.ComputableInPolyTime.fst); polytime
end
""")
        cls._compile("CslibFrontier/Demo/FooByNonMatch", """\
module
public import CslibFrontier.Demo.Stubs

public section
def foo_by (n : Nat) : Nat := n
def growth_poly : Nat := 0
theorem usesFooBy : foo_by growth_poly = foo_by growth_poly := rfl

theorem manualGrowthStillFlagged : Turing.MultiTapeTM.PolyBounded 0 := by
  exact Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.const
end
""")

    def _run(self, stdin_lines: list[str]) -> tuple[list[dict], dict]:
        rows = fl.run_binary(
            self.root, "tactics", self.build, scan_all=False,
            stdin_text="\n".join(stdin_lines) + "\n",
        )
        summary = next(r for r in rows if r.get("summary"))
        findings = [r for r in rows if "rule" in r]
        return findings, summary

    def test_tier_a_and_c_rules(self) -> None:
        findings, summary = self._run(["CslibFrontier.Foundations.TierAFixture\t*"])
        self.assertEqual(summary["scanned"], 1)
        self.assertEqual(summary["incomplete"], [])
        by_rule: dict[str, list[dict]] = {}
        for f in findings:
            by_rule.setdefault(f["rule"], []).append(f)

        # `foundations-mono-type`: ONLY `badMono` fires (not `goodPoly`, `annotatedMono`, `privateMono`).
        mono = by_rule.get("foundations-mono-type", [])
        self.assertEqual(len(mono), 1, mono)
        self.assertIn("badMono", mono[0]["message"])

        # `tactic-mode-def`: `badTacticDef`, `badClassicalDef`, `badDefaultParamDef`,
        # `badLongHeaderDef`, and `badAfterQuoteChar` fire (not `okAbbrev`, `okWhere`, `okAutoParamDef`).
        tdefs = by_rule.get("tactic-mode-def", [])
        self.assertEqual(len(tdefs), 5, tdefs)
        for expected in ("badTacticDef", "badClassicalDef", "badDefaultParamDef", "badLongHeaderDef", "badAfterQuoteChar"):
            self.assertTrue(any(expected in f["message"] for f in tdefs), (expected, tdefs))
        self.assertTrue(any("badClassicalDef" in f["message"] and "open Classical in" in f["message"] for f in tdefs))

        # `long-inline-def-by`: `longInlineDef` and `longInlineAfterMeta` fire (not `metaLongInline`).
        long_inline = by_rule.get("long-inline-def-by", [])
        self.assertEqual(len(long_inline), 2, long_inline)
        self.assertTrue(any("longInlineDef" in f["message"] for f in long_inline))
        self.assertTrue(any("longInlineAfterMeta" in f["message"] for f in long_inline))
        self.assertFalse(any("metaLongInline" in f["message"] for f in long_inline))

        # `function-extend-handroll`: BOTH `badExtend` (`Classical.choose h`) and `badExtendDot` (`h.choose`) fire.
        extends = by_rule.get("function-extend-handroll", [])
        self.assertEqual(len(extends), 2, extends)
        src_lines = (self.root / "CslibFrontier/Foundations/TierAFixture.lean").read_text(encoding="utf-8").splitlines()
        dot_line = next(i + 1 for i, ln in enumerate(src_lines) if "g h.choose" in ln)
        self.assertTrue(any(f["line"] == dot_line for f in extends), (dot_line, extends))

        # `eqvgen-induction`: `badEqvGen` fires.
        self.assertEqual(len(by_rule.get("eqvgen-induction", [])), 1, by_rule)

    def test_tier_b_imports_and_zero_fp_on_tactic_invocation(self) -> None:
        findings, summary = self._run([
            "CslibFrontier.Demo.MixedFixture\t*",
            "CslibFrontier.Demo.CleanImports\t*",
            "CslibFrontier.Demo.ExtraModUseFixture\t*",
        ])
        self.assertEqual(summary["scanned"], 3)
        self.assertEqual(summary["incomplete"], [])
        self.assertGreater(summary["extraModUses"], 0, "Lean.extraModUses decoding returned 0 entries")

        # CleanImports (`shake: keep` + commented `import all`) and ExtraModUseFixture
        # (exported `Lean.extraModUses` entry for `Mathlib.Tactic.Linarith`) must produce 0 findings.
        clean_fs = [f for f in findings if f["path"].endswith("CleanImports.lean")]
        self.assertEqual(clean_fs, [])
        extra_fs = [f for f in findings if f["path"].endswith("ExtraModUseFixture.lean")]
        self.assertEqual(extra_fs, [])

        mixed = [f for f in findings if f["path"].endswith("MixedFixture.lean")]
        rules = {f["rule"] for f in mixed}
        self.assertTrue({
            "public-tactic-import",
            "added-import-all",
            "polytime-bypass",
            "junk-boundary-lemma",
            "cast-linarith-bypass",
            "finset-card-bypass",
            "update-simp-bypass",
        }.issubset(rules), mixed)

        # `goodPolytime` invokes `by polytime` -> only `badPolytime` is flagged!
        pt = [f for f in mixed if f["rule"] == "polytime-bypass"]
        self.assertEqual(len(pt), 1, pt)
        self.assertIn("badPolytime", pt[0]["message"])

        # `okZeroNamed` is exempt -> only `badJunkDiv` is flagged!
        junk = [f for f in mixed if f["rule"] == "junk-boundary-lemma"]
        self.assertEqual(len(junk), 1, junk)
        self.assertIn("badJunkDiv", junk[0]["message"])

        # `okCastLinarithArgs` uses `push_cast [...]` -> only `badCastLinarith` is flagged!
        cast = [f for f in mixed if f["rule"] == "cast-linarith-bypass"]
        self.assertEqual(len(cast), 1, cast)

    def test_line_range_filtering_scopes_findings(self) -> None:
        # Line 1..2 only covers `module` and `public import CslibFrontier.Demo.Stubs`.
        findings, _ = self._run(["CslibFrontier.Demo.MixedFixture\t1-2"])
        self.assertEqual(findings, [])

    def test_prefix_sharing_imports_match_exact_module_line(self) -> None:
        findings, summary = self._run(["CslibFrontier.Demo.PrefixImports\t*"])
        self.assertEqual(summary["scanned"], 1)
        self.assertEqual(summary["incomplete"], [])
        by_rule = {f["rule"]: f for f in findings}
        self.assertEqual(len(findings), 2, findings)
        self.assertEqual(by_rule["public-tactic-import"]["line"], 3)
        self.assertEqual(by_rule["added-import-all"]["line"], 5)
        # Filtering to the commented prefix lines (2 and 4) yields 0 findings.
        scoped_empty, _ = self._run(["CslibFrontier.Demo.PrefixImports\t2-2,4-4"])
        self.assertEqual(scoped_empty, [])

    def test_one_line_tactic_proofs_and_keyword_word_boundary(self) -> None:
        findings, summary = self._run([
            "CslibFrontier.Demo.OneLineTactics\t*",
            "CslibFrontier.Demo.FooByNonMatch\t*",
        ])
        self.assertEqual(summary["scanned"], 2)
        self.assertEqual(summary["incomplete"], [])
        one_line = [f for f in findings if f["path"].endswith("OneLineTactics.lean")]
        self.assertEqual(one_line, [], one_line)
        foo_by = [f for f in findings if f["path"].endswith("FooByNonMatch.lean")]
        self.assertEqual([f["rule"] for f in foo_by], ["growth-poly-bypass"], foo_by)

    def test_wrapper_run_binary_and_main_end_to_end(self) -> None:
        rows = fl.run_binary(self.root, "tactics", self.build, scan_all=True, stdin_text="")
        summary = next(r for r in rows if r.get("summary"))
        self.assertGreaterEqual(summary["scanned"], 7)
        self.assertEqual(summary["incomplete"], [])
        self.assertGreater(summary["extraModUses"], 0)
        rules = {r["rule"] for r in rows if "rule" in r}
        self.assertTrue({"foundations-mono-type", "function-extend-handroll", "public-tactic-import"}.issubset(rules))

        summary_file = self.root / "e2e-summary.md"
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = fl.main([
                "tactics", "--all", "--github",
                "--root", str(self.root), "--lib-dir", str(self.build),
                "--summary-file", str(summary_file),
            ])
        self.assertEqual(rc, 0)
        written = summary_file.read_text(encoding="utf-8")
        self.assertIn("### Tactic adoption and hygiene notice (advisory)", written)
        self.assertNotIn("skipped: the tool failed", written)
        self.assertIn("`function-extend-handroll`", written)
        self.assertIn("::notice file=", buf.getvalue())

        rep_buf = io.StringIO()
        with contextlib.redirect_stdout(rep_buf):
            rc2 = fl.main(["tactics", "--report", "--root", str(self.root), "--lib-dir", str(self.build)])
        self.assertEqual(rc2, 0)
        self.assertIn("| Rule | Count |", rep_buf.getvalue())

    def test_corrupt_olean_recorded_as_incomplete_without_aborting(self) -> None:
        corrupt = self.build / "CslibFrontier/Demo/CorruptFixture.olean"
        corrupt.write_bytes(b"not a valid olean")
        try:
            rows = fl.run_binary(
                self.root, "tactics", self.build, scan_all=False,
                stdin_text="CslibFrontier.Demo.CorruptFixture\t*\nCslibFrontier.Demo.CleanImports\t*\n",
            )
        finally:
            corrupt.unlink(missing_ok=True)
        summary = next(r for r in rows if r.get("summary"))
        self.assertEqual(summary["scanned"], 1)
        self.assertEqual(len(summary["incomplete"]), 1, summary["incomplete"])
        self.assertIn("CorruptFixture.lean", summary["incomplete"][0])


if __name__ == "__main__":
    unittest.main()
