"""Unit tests for scripts/check_tactic_adoption.py."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_tactic_adoption as cta  # noqa: E402

HEADER = "module\n-- upstream: candidate\n\npublic import CslibFrontier.Init\n\npublic section\n\n"


def rules(path: str, text: str, ranges: list[tuple[int, int]] | None = None) -> list[str]:
    return [f.rule for f in cta.scan_file(path, text, ranges)]


class RuleTests(unittest.TestCase):
    def test_polytime_bypass(self) -> None:
        body = (
            "theorem p : True := by\n"
            "  have h1 := ComputableInPolyTime.comp f g\n"
            "  have h2 := ComputableInPolyTime.prod f g\n"
            "  have h3 := ComputableInPolyTime.fst\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", HEADER + body), ["polytime-bypass"])

        # Only 2 calls does not trigger.
        two_calls = (
            "theorem p : True := by\n"
            "  have h1 := ComputableInPolyTime.comp f g\n"
            "  have h2 := ComputableInPolyTime.snd\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", HEADER + two_calls), [])

        # Importing either PolyTime or RealizePPT suppresses.
        with_pt = HEADER + "import CslibFrontier.Tactic.PolyTime\n\n" + body
        with_rppt = HEADER + "public import CslibFrontier.Tactic.RealizePPT\n\n" + body
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", with_pt), [])
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", with_rppt), [])

        # Self-exempt directories.
        self.assertEqual(
            rules("CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Core.lean",
                  HEADER + body),
            [],
        )
        self.assertEqual(rules("CslibFrontier/Tactic/PolyTime/Extra.lean", HEADER + body), [])

    def test_cast_linarith_bypass(self) -> None:
        exact_mod = (
            "theorem t (a b : Nat) (h : a ≤ b) : (a : Real) ≤ b := by\n"
            "  have h1 : (a : Real) ≤ b := by exact_mod_cast h\n"
            "  linarith\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + exact_mod), ["cast-linarith-bypass"])

        # Within 3 lines with nlinarith -> suggests cast_nlinarith.
        exact_mod_3 = (
            "theorem t : True := by\n"
            "  have h1 : (a : Real) ≤ b := by exact_mod_cast h\n"
            "  have h2 : True := trivial\n"
            "  have h3 : True := trivial\n"
            "  nlinarith\n"
        )
        hits = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + exact_mod_3)
        self.assertEqual([h.rule for h in hits], ["cast-linarith-bypass"])
        self.assertIn("cast_nlinarith", hits[0].message)

        # 4 lines apart does not trigger.
        exact_mod_4 = (
            "theorem t : True := by\n"
            "  have h1 : (a : Real) ≤ b := by exact_mod_cast h\n"
            "  have h2 : True := trivial\n"
            "  have h3 : True := trivial\n"
            "  have h4 : True := trivial\n"
            "  linarith\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + exact_mod_4), [])

        # push_cast immediately before linarith (next line or same line).
        push_next = "theorem t : True := by\n  push_cast\n  linarith\n"
        push_same = "theorem t : True := by\n  push_cast; nlinarith\n"
        push_separated = "theorem t : True := by\n  push_cast\n  ring_nf\n  linarith\n"
        already_cast = "theorem t : True := by\n  push_cast\n  cast_linarith\n"
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + push_next), ["cast-linarith-bypass"])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + push_same), ["cast-linarith-bypass"])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + push_separated), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + already_cast), [])

        # Same-line `push_cast; linarith` followed by another `linarith` does not double-report.
        two_goals = (
            "theorem t : True := by\n"
            "  · push_cast; linarith\n"
            "  · linarith\n"
        )
        self.assertEqual(len(cta.scan_file("CslibFrontier/Area/A.lean", HEADER + two_goals)), 1)

        # Self-exempt file.
        self.assertEqual(rules("CslibFrontier/Tactic/LinarithCast.lean", HEADER + exact_mod), [])

    def test_pmf_bypass(self) -> None:
        swap_code = (
            "theorem t : True := by\n"
            "  rw [PMF.bind_comm]\n"
            "  exact congrArg (PMF.bind p) rfl\n"
        )
        hits = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + swap_code)
        self.assertEqual([h.rule for h in hits], ["pmf-bypass"])
        self.assertIn("pmf_swap", hits[0].message)

        only_comm = "theorem t : True := by\n  rw [PMF.bind_comm]\n"
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + only_comm), [])

        norm_code = (
            "theorem t : True := by\n"
            "  simp only [PMF.bind_bind,\n"
            "    PMF.bind_map]\n"
        )
        hits2 = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + norm_code)
        self.assertEqual([h.rule for h in hits2], ["pmf-bypass"])
        self.assertIn("pmf_norm", hits2[0].message)

        only_one_simp = "theorem t : True := by\n  simp only [PMF.bind_bind]\n"
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + only_one_simp), [])

        # Self-exempt files.
        self.assertEqual(rules("CslibFrontier/Languages/Probabilistic/Norm.lean", HEADER + norm_code), [])
        self.assertEqual(rules("CslibFrontier/Tactic/PMFSwap.lean", HEADER + swap_code), [])

    def test_finset_card_bypass(self) -> None:
        code = (
            "theorem t : True := by\n"
            "  have h1 := Finset.card_union_add_card_inter s t\n"
            "  have h2 := Finset.card_le_card hsub\n"
            "  have h3 := Finset.card_sdiff hsub\n"
            "  omega\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + code), ["finset-card-bypass"])

        two_lemmas = (
            "theorem t : True := by\n"
            "  have h1 := Finset.card_le_card hsub\n"
            "  have h2 := Finset.card_sdiff hsub\n"
            "  omega\n"
        )
        no_omega = (
            "theorem t : True := by\n"
            "  have h1 := Finset.card_union_add_card_inter s t\n"
            "  have h2 := Finset.card_le_card hsub\n"
            "  have h3 := Finset.card_sdiff hsub\n"
            "  exact h1\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + two_lemmas), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + no_omega), [])
        self.assertEqual(rules("CslibFrontier/Tactic/FinsetCard.lean", HEADER + code), [])

    def test_eqvgen_induction(self) -> None:
        code = (
            "theorem t (h : Relation.EqvGen r a b) : f a = f b := by\n"
            "  induction h with\n"
            "  | rel _ _ hr => exact hr\n"
            "  | refl _ => rfl\n"
            "  | symm _ _ _ ih => exact ih.symm\n"
            "  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + code), ["eqvgen-induction"])

        missing_symm = (
            "theorem t (h : Foo a b) : f a = f b := by\n"
            "  induction h with\n"
            "  | rel _ _ hr => exact hr\n"
            "  | refl _ => rfl\n"
            "  | trans _ _ _ ih1 ih2 => exact ih1.trans ih2\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + missing_symm), [])

    def test_function_extend_handroll(self) -> None:
        code = (
            "def f (col : Fin n → C) (c : C) : Option (Fin n) :=\n"
            "  if h : ∃ i : Fin n, col i = c then some h.choose else none\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + code), ["function-extend-handroll"])

        multiline = (
            "def f (col : Fin n → C) (c : C) : Option (Fin n) :=\n"
            "  if h : ∃ i : Fin n,\n"
            "      col i = c then\n"
            "    some h.choose\n"
            "  else none\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + multiline), ["function-extend-handroll"])

        no_eq = "def f (p : Nat → Prop) : Nat := if h : ∃ n, p n then h.choose else 0\n"
        no_choose = "def f (g : Nat → Nat) (y : Nat) : Bool := if h : ∃ x, g x = y then true else false\n"
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + no_eq), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + no_choose), [])

    def test_simplex_compact_handroll(self) -> None:
        code = (
            "theorem simplex_compact : IsCompact S := by\n"
            "  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub\n"
        )
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + code), ["simplex-compact-handroll"])
        self.assertEqual(
            rules("CslibFrontier/Foundations/Topology/NonnegSumCompact.lean", HEADER + code),
            [],
        )
        missing_one = "theorem t : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc\n"
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + missing_one), [])

    def test_tactic_mode_def(self) -> None:
        code = (
            "def badDef (n : Nat) : Nat := by\n"
            "  exact n + 1\n"
            "def goodDef (n : Nat) : Nat := n + 1\n"
            "def defaultProof (h : True := by trivial) : Nat := 0\n"
            "abbrev okAbbrev : Nat := by exact 0\n"
            "instance okInst : Nonempty Nat := by exact ⟨0⟩\n"
            "theorem okThm : True := by trivial\n"
            "lemma okLem : True := by trivial\n"
        )
        hits = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + code)
        self.assertEqual([(h.rule, "badDef" in h.message) for h in hits], [("tactic-mode-def", True)])

    def test_added_import_all(self) -> None:
        code = (
            "module\n"
            "public import CslibFrontier.Init\n"
            "import all CslibFrontier.Foo.Bar\n"
            "public import all CslibFrontier.Foo.Baz\n"
            "import CslibFrontier.Foo.Normal\n"
        )
        hits = cta.scan_file("CslibFrontier/Area/A.lean", code)
        self.assertEqual([h.rule for h in hits], ["added-import-all", "added-import-all"])
        self.assertIn("CslibFrontier.Foo.Bar", hits[0].message)
        self.assertIn("CslibFrontier.Foo.Baz", hits[1].message)

    def test_noncomputable_runtime_prose(self) -> None:
        bad = (
            "/-- Computes an exact equilibrium in strongly polynomial time. -/\n"
            "noncomputable def fisherAlgo : Nat := 0\n"
        )
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + bad), ["noncomputable-runtime-prose"])

        bad_rt = (
            "/-- Achieving polynomial-time convergence with running time O(n^2). -/\n"
            "@[expose]\n"
            "public noncomputable def algo2 : Nat := 0\n"
        )
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + bad_rt), ["noncomputable-runtime-prose"])

        qualified_oracle = (
            "/-- Strongly polynomial program using O(n^2) max-flow oracle calls. -/\n"
            "noncomputable def algoOracle : Nat := 0\n"
        )
        qualified_query = (
            "/-- Polynomial time query bound. -/\n"
            "noncomputable def algoQuery : Nat := 0\n"
        )
        qualified_step = (
            "/-- Running time measured in step count. -/\n"
            "noncomputable def algoStep : Nat := 0\n"
        )
        computable_def = (
            "/-- Runs in polynomial time. -/\n"
            "def compAlgo : Nat := 0\n"
        )
        module_doc_only = (
            "/-! Strongly polynomial algorithm. -/\n"
            "noncomputable def noDoc : Nat := 0\n"
        )
        for src in (qualified_oracle, qualified_query, qualified_step, computable_def, module_doc_only):
            with self.subTest(src=src.splitlines()[0]):
                self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + src), [])

    def test_weakened_order_endpoint(self) -> None:
        bad = (
            "theorem lyapunov_le (hab : a ≤ b) : f b ≤ f a := by\n"
            "  have hanti : AntitoneOn f (Set.Icc a b) := by exact h\n"
            "  exact hanti ha hb hab\n"
        )
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + bad), ["weakened-order-endpoint"])

        bad_strict = (
            "theorem lyapunov_lt (hab : a < b) : f b < f a := by\n"
            "  have hstrict : StrictAntiOn f (Set.Icc a b) := by exact h\n"
            "  exact hstrict ha hb hab\n"
        )
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + bad_strict), ["weakened-order-endpoint"])

        good_endpoint = (
            "theorem lyapunov_anti : AntitoneOn f (Set.Icc a b) := by\n"
            "  have hanti : AntitoneOn f (Set.Icc a b) := by exact h\n"
            "  exact hanti\n"
        )
        good_exists = (
            "theorem exists_root : ∃! x, 0 < x ∧ f x = y := by\n"
            "  have hanti : StrictAntiOn f (Set.Ici 0) := by exact h\n"
            "  exact hx\n"
        )
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + good_endpoint), [])
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + good_exists), [])

    def test_foundations_mono_type(self) -> None:
        code = (
            "theorem mono_parens (X : Type) : True := trivial\n"
            "theorem mono_braces {Y : Type} : True := trivial\n"
            "theorem poly_star (X : Type*) : True := trivial\n"
            "theorem poly_u (X : Type u) : True := trivial\n"
            "private theorem priv_mono (X : Type) : True := trivial\n"
            "theorem body_exists : ∃ (C : Type), Nonempty C := ⟨Unit, ⟨()⟩⟩\n"
        )
        hits = cta.scan_file("CslibFrontier/Foundations/FieldTheory/A.lean", HEADER + code)
        self.assertEqual([h.rule for h in hits], ["foundations-mono-type", "foundations-mono-type"])
        self.assertIn("mono_parens", hits[0].message)
        self.assertIn("mono_braces", hits[1].message)

        # Outside Foundations/ -> never triggers.
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + code), [])

        # Inside module without public section: only `public` declarations trigger.
        no_pub_sec = (
            "module\n"
            "public import CslibFrontier.Init\n"
            "theorem implicit_priv (X : Type) : True := trivial\n"
            "public theorem explicit_pub (X : Type) : True := trivial\n"
        )
        hits2 = cta.scan_file("CslibFrontier/Foundations/A.lean", no_pub_sec)
        self.assertEqual(len(hits2), 1)
        self.assertIn("explicit_pub", hits2[0].message)

    def test_comments_and_strings_are_masked(self) -> None:
        code = (
            "-- import all CslibFrontier.Fake\n"
            "/- def commented : Nat := by\n"
            "  have := ComputableInPolyTime.comp f g\n"
            "  have := ComputableInPolyTime.prod f g\n"
            "  have := ComputableInPolyTime.fst\n"
            "  push_cast\n"
            "  linarith\n"
            "  /- nested comment -/\n"
            "-/\n"
            "/-- Docstring mentioning `isCompact_univ_pi`, `isCompact_Icc`, `of_isClosed_subset`,\n"
            "    `PMF.bind_comm`, `congrArg (PMF.bind p)` and `if h : ∃ x, f x = y then h.choose`. -/\n"
            "def strLiteral : String := \"def fake : Nat := by push_cast; linarith\"\n"
        )
        self.assertEqual(rules("CslibFrontier/Foundations/A.lean", HEADER + code), [])


class GitAndCLITests(unittest.TestCase):
    def _init_repo(self, tmp: str) -> tuple[pathlib.Path, object]:
        repo = pathlib.Path(tmp)
        env = {
            "GIT_AUTHOR_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_COMMITTER_EMAIL": "test@example.com",
            "PATH": os.environ.get("PATH", ""),
        }

        def git(*args: str) -> str:
            return subprocess.check_output(["git", *args], cwd=repo, env=env, text=True).strip()

        git("init", "-q", "-b", "main")
        (repo / "CslibFrontier" / "Foundations").mkdir(parents=True)
        return repo, git

    def test_base_ref_only_flags_changed_lines_and_github_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            target = repo / "CslibFrontier" / "Foundations" / "Sample.lean"
            # Pre-existing finding on main: must NOT be flagged when untouched.
            base_text = (
                HEADER
                + "theorem old_mono (X : Type) : True := trivial\n"
                + "theorem old_cast : True := by\n  push_cast\n  linarith\n"
            )
            target.write_text(base_text, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Add two new findings on a branch while keeping old lines untouched.
            updated = (
                base_text
                + "def new_tactic_def : Nat := by\n  exact 0\n"
                + "theorem new_mono (Y : Type) : True := trivial\n"
            )
            target.write_text(updated, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "topic")
            c2 = git("rev-parse", "HEAD")

            summary = repo / "summary.md"
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary)
            try:
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cta.main([
                        "--base", c1, "--ref", c2, "--root", str(repo), "--github", "--limit", "1",
                    ])
                self.assertEqual(rc, 0)
                out = buf.getvalue()
                self.assertIn("2 advisory finding(s) across 1 file(s) scanned", out)
                self.assertIn("Showing first 1.", out)
                self.assertNotIn("old_mono", out)
                self.assertNotIn("old_cast", out)
                notices = [ln for ln in out.splitlines() if ln.startswith("::notice ")]
                self.assertEqual(len(notices), 1)
                self.assertIn("file=CslibFrontier/Foundations/Sample.lean", notices[0])

                sum_text = summary.read_text(encoding="utf-8")
                self.assertIn("### Tactic adoption and hygiene notice (advisory)", sum_text)
                self.assertNotIn("::notice", sum_text)

                # `--report` scans the whole file including pre-existing findings and prints table.
                buf_rep = io.StringIO()
                with contextlib.redirect_stdout(buf_rep):
                    rc_rep = cta.main(["--report", "--ref", c2, "--root", str(repo)])
                self.assertEqual(rc_rep, 0)
                rep_out = buf_rep.getvalue()
                self.assertIn("| Rule | Count |", rep_out)
                self.assertIn("old_mono", rep_out)
                self.assertIn("new_tactic_def", rep_out)
            finally:
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_advisory_exits_zero_on_bad_base(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _ = self._init_repo(tmp)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cta.main(["--base", "no-such-ref", "--root", str(repo)])
            self.assertEqual(rc, 0)
            self.assertIn("skipped: the tool failed", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
