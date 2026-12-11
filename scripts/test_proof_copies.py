"""Unit tests for scripts/proof_copies.py: local names, logical lines, which repeated blocks are
reported, the changed-lines mode on a scratch repository, the reports and the advisory exits."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import random
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import proof_copies as pc  # noqa: E402

HEADER = "module\n\npublic section\n\nnamespace Fixture\n\n"


def block(h: str = "h", k: str = "k", hk: str = "hk", lemma: str = "Nat.add_comm",
          indent: str = "  ") -> str:
    """Five substantive tactic lines, as a copied block; the names can vary."""
    lines = [f"obtain ⟨{k}, {hk}⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ {h})",
             f"rw [{hk}, {lemma}, Nat.add_sub_cancel] at {h}",
             f"refine Nat.le_trans (Nat.le_add_right {k} 1) ?_",
             f"exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate {k} true)))",
             "exact absurd (Nat.lt_irrefl 0) (Nat.not_lt_zero 0)"]
    return "".join(f"{indent}{line}\n" for line in lines)


def theorem(name: str, body: str, binder: str = "h") -> str:
    return f"theorem {name} (n : Nat) ({binder} : n < 5) : n ≤ 5 := by\n{body}\n"


def twin_block(v: str, bound: str, step: str, lem: str, close: str, indent: str = "  ") -> str:
    """Five substantive tactic lines parameterized by five non-local names (exceeds
    `max_renamed=2`, within `local_max_renamed=6`)."""
    lines = [
        f"obtain ⟨k, hk⟩ := {bound} (Nat.le_of_lt_succ h)",
        f"rw [hk, {lem}, {step}] at h",
        f"refine Nat.le_trans ({v} k 1) ?_",
        f"exact {close} (Nat.zero_le (List.length (List.replicate k true)))",
        "exact absurd (Nat.lt_irrefl 0) (Nat.not_lt_zero 0)",
    ]
    return "".join(f"{indent}{line}\n" for line in lines)


class LocalNameTests(unittest.TestCase):
    def names(self, line: str) -> set[str]:
        return pc.bound_names(pc.tokens(line))

    def test_binding_forms(self) -> None:
        self.assertEqual(self.names("intro x hx"), {"x", "hx"})
        self.assertEqual(self.names("rintro ⟨x, rfl⟩ | ⟨y, hy⟩"), {"x", "y", "hy"})
        self.assertEqual(self.names("obtain ⟨k, hk⟩ : ∃ k, P k := foo"), {"k", "hk"})
        self.assertEqual(self.names("rcases h with ⟨a, b⟩"), {"a", "b"})
        self.assertEqual(self.names("have hle (x : α) : f x ≤ g x := bar"), {"hle", "x"})
        self.assertEqual(self.names("set m := n + 1 with hm"), {"m", "hm"})
        self.assertEqual(self.names("refine fun a ha => ?_"), {"a", "ha"})
        self.assertEqual(self.names("case succ n ih => simp"), {"n", "ih"})
        self.assertEqual(self.names("| succ n ih => exact ih"), {"n", "ih"})
        self.assertEqual(self.names("| x :: xs => rfl"), {"x", "xs"})
        self.assertEqual(self.names("by_cases hp : p.Prime"), {"hp"})
        # Without a name, `by_cases` binds nothing: `Nat.Prime` and `p` are not bound here.
        self.assertEqual(self.names("by_cases Nat.Prime p"), set())
        self.assertEqual(self.names("have : ∀ y ∈ s, y ≤ t := foo"), {"y"})
        # `generalize` binds both the optional hypothesis before `:` and the variable after `=`.
        self.assertEqual(self.names("generalize h : f a = x"), {"h", "x"})
        self.assertEqual(self.names("generalize f a = x"), {"x"})
        self.assertEqual(self.names("generalize h1 : f a = x, h2 : g b = y at h0"),
                         {"h1", "x", "h2", "y"})
        self.assertEqual(self.names("generalize h : (a = b) = p"), {"h", "p"})
        self.assertEqual(self.names("generalize (a : Nat) = x"), {"x"})
        self.assertEqual(self.names("generalize h : f a = x; exact x"), {"h", "x"})

    def test_signature(self) -> None:
        # Anonymous instance binders and the statement's free names are not local.
        self.assertEqual(pc.signature_names(" {α : Type} [Fintype α] (s t : Finset α) "
                                            "[inst : DecidableEq α] : ∀ x ∈ s, f x = g t"),
                         {"α", "s", "t", "inst", "x"})
        self.assertEqual(pc.signature_names(" ⦃a b⦄ (h : a ≤ b) : {x | x ≤ a} ⊆ {y | y ≤ b}"),
                         {"a", "b", "h", "x", "y"})

    def test_normalize_keeps_projections(self) -> None:
        line = pc.Line(1, 1, pc.tokens("· exact (hle.trans h.le).ge"))
        pc.normalize(line, {"hle", "h"})
        self.assertEqual(" ".join(line.norm), "exact ( ?.trans ?.le ) . ge")


class ScanTests(unittest.TestCase):
    def test_logical_lines_comments_and_names(self) -> None:
        text = HEADER + (
            "/-- A docstring that mentions theorem bogus : True := by trivial -/\n"
            "theorem one (n : Nat) (h : n < 5) : n ≤ 5 := by\n"
            "  -- a comment\n"
            "  simp only [Nat.add_zero,\n"
            "    Nat.zero_add]\n"
            "  /- a block comment -/\n"
            "  exact Nat.le_of_lt h\n"
            "def notAProof : Nat := 3\n"
            "private lemma two : True := trivial\n")
        proofs = pc.scan_file(text, "CslibFrontier/A.lean")
        self.assertEqual([(p.name, p.line) for p in proofs], [("one", 8), ("two", 15)])
        lines = proofs[0].lines
        self.assertEqual([(line.start, line.end) for line in lines], [(10, 11), (13, 13)])
        self.assertEqual(" ".join(lines[1].norm), "exact Nat.le_of_lt ?")

    def test_unterminated_comment_is_skipped(self) -> None:
        self.assertEqual(pc.scan_file("theorem t : True := by\n  /- open\n", "X.lean"), [])
        self.assertEqual(pc.scan_shapes("theorem t : True := by\n  /- open\n", 4), [])

    def test_scan_shapes_matches_scan_file_on_unicode_and_continuations(self) -> None:
        text = HEADER + (
            "theorem tricky (x : Nat) (h : x < 5) : x ≤ 5 := by\n"
            "  · by\n"
            "  have h1 := (x + 1)⁻¹\n"
            "  have h2 := «unclosed\n"
            "  have «quoted» := (Nat.add_comm\n"
            "    (x + 1) 2)\n"
            "  refine ?_ <;>\n"
            "    <;> exact ?m\n"
            "  exact Nat.le_of_lt h\n")
        expected = [[line.shape for line in p.lines]
                    for p in pc.scan_file(text, "CslibFrontier/A.lean") if len(p.lines) >= 4]
        self.assertEqual(pc.scan_shapes(text, 4), expected)
        self.assertEqual(len(expected[0]), 5)


class DetectionTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def write(self, rel: str, *theorems: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(HEADER + "\n".join(theorems), encoding="utf-8")

    def find(self, *, scope: str = "repo", **thresholds: int) -> list[pc.Copy]:
        paths = sorted(str(p.relative_to(self.root))
                       for p in (self.root / "CslibFrontier").rglob("*.lean"))
        return pc.find(self.root, paths, None, scope=scope, **thresholds)[0]

    def pairs(self, *, scope: str = "repo", **thresholds: int) -> list[tuple[str, str]]:
        return sorted(tuple(sorted((c.a.name, c.b.name)))
                      for c in self.find(scope=scope, **thresholds))

    def test_copy_in_one_file_with_renamed_locals(self) -> None:
        self.write("CslibFrontier/Area/A.lean",
                   theorem("first", block()),
                   theorem("second", "  have hpos : 0 < 1 := Nat.one_pos\n"
                           + block(h="hlt", k="m", hk="hm"), binder="hlt"),
                   theorem("unrelated", "  exact Nat.le_of_lt (Nat.lt_succ_of_lt h)"))
        found = self.find()
        self.assertEqual([(c.a.name, c.b.name) for c in found], [("first", "second")])
        copy = found[0]
        self.assertEqual((copy.n, copy.renamed, copy.span("a"), copy.span("b")),
                         (5, (), (8, 12), (17, 21)))
        self.assertIn("`first` (lines 8–12) and `second` (lines 17–21) share 5 tactic lines",
                      copy.text())

    def test_generalize_bound_variable_is_not_counted_as_renaming(self) -> None:
        def gen_body(hyp: str, var: str) -> str:
            return (
                f"  generalize {hyp} : Nat.succ n = {var}\n"
                f"  rw [Nat.add_comm, Nat.add_sub_cancel, Nat.add_zero] at {hyp}\n"
                f"  refine Nat.le_trans (Nat.le_add_right {var} 1) ?_\n"
                f"  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate {var} true)))\n"
                "  exact absurd (Nat.lt_irrefl 0) (Nat.not_lt_zero 0)\n"
            )

        self.write("CslibFrontier/Gen/A.lean",
                   theorem("gen_a", gen_body("h1", "x")),
                   theorem("gen_b", gen_body("h2", "y")))
        proofs = pc.scan_file((self.root / "CslibFrontier/Gen/A.lean").read_text(), "CslibFrontier/Gen/A.lean")
        # `x` is bound by `generalize`, so line 0 carries only `Nat.succ` (weight=1), not `x`.
        self.assertEqual(proofs[0].lines[0].weight, 1)
        found = self.find()
        self.assertEqual([(c.a.name, c.b.name, c.renamed) for c in found],
                         [("gen_a", "gen_b", ())])

    def test_fast_prefilter_preserves_exact_parity_on_tricky_syntax(self) -> None:
        # Exercise every edge case of the fast background prefilter: same-line `:= by <first>`,
        # `· by` pure lines, `<;>` continuations, char/string/raw-string literals containing
        # brackets, nested comments, and guillemet identifiers.
        tricky = (
            "  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ h)\n"
            "  · by\n"
            "  rw [hk, Nat.add_comm, Nat.add_sub_cancel] at h\n"
            "  refine Nat.le_trans (Nat.le_add_right k 1) ?_\n"
            "    <;> exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate k true)))\n"
            "  exact absurd (Nat.lt_irrefl 0) (Nat.not_lt_zero 0)\n"
        )
        same_line_head = (
            "theorem bg_same_line (n : Nat) (h : n < 5) : n ≤ 5 := by "
            "obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ h)\n"
            "  · by\n"
            "  rw [hk, Nat.add_comm, Nat.add_sub_cancel] at h\n"
            "  refine Nat.le_trans (Nat.le_add_right k 1) ?_\n"
            "    <;> exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate k true)))\n"
            "  exact absurd (Nat.lt_irrefl 0) (Nat.not_lt_zero 0)\n"
        )
        literals_preamble = (
            "def c1 : Char := '('\n"
            'def s1 : String := "\\"(" \n'
            'def r1 : String := r#"([{"#\n'
            "/- outer /- ( -/ -/\n"
        )
        self.write("CslibFrontier/Tricky/Exam.lean", theorem("exam_t", tricky))
        self.write("CslibFrontier/Other/BgSameLine.lean", literals_preamble + same_line_head)
        self.write("CslibFrontier/Other/BgGuillemet.lean",
                   "def «weird(» : Nat := 0\n" + theorem("bg_guil", tricky))
        self.write("CslibFrontier/Other/BgNoise.lean",
                   theorem("bg_noise", "  intro a\n  simp\n  omega\n  rfl\n"))

        full_found, _ = pc.find(
            self.root,
            [
                "CslibFrontier/Tricky/Exam.lean",
                "CslibFrontier/Other/BgSameLine.lean",
                "CslibFrontier/Other/BgGuillemet.lean",
                "CslibFrontier/Other/BgNoise.lean",
            ],
            None,
            scope="repo",
        )
        sub_found, _ = pc.find(self.root, ["CslibFrontier/Tricky/Exam.lean"], None, scope="repo")
        sub_pairs = sorted((c.a.name, c.b.name) for c in sub_found)
        full_exam_pairs = sorted(
            (c.a.name, c.b.name) if c.a.name == "exam_t" else (c.b.name, c.a.name)
            for c in full_found
            if "exam_t" in (c.a.name, c.b.name)
        )
        self.assertEqual(sub_pairs, [("exam_t", "bg_guil"), ("exam_t", "bg_same_line")])
        self.assertEqual(sub_pairs, full_exam_pairs)

    def test_guillemet_in_examined_file_matches_plain_background_and_preserves_max_copies(self) -> None:
        def body_with_local(ident: str) -> str:
            return (
                "  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ h)\n"
                "  rw [hk, Nat.add_comm, Nat.add_sub_cancel, Nat.add_zero] at h\n"
                f"  have {ident} := Nat.add_comm n 1\n"
                "  refine Nat.le_trans (Nat.le_add_right k 1) ?_\n"
                "  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate k true)))\n"
            )

        # 1. False-negative regression: examined proof uses `«x:y»` (present in every 4-line tail),
        #    while background proof has no `«` and uses plain `xy`.
        self.write("CslibFrontier/Exam/A.lean", theorem("exam_guil5", body_with_local("«x:y»")))
        self.write("CslibFrontier/Bg/B.lean", theorem("bg_plain5", body_with_local("xy")))
        full_fn, _ = pc.find(
            self.root, ["CslibFrontier/Exam/A.lean", "CslibFrontier/Bg/B.lean"], None, scope="repo"
        )
        sub_fn, _ = pc.find(self.root, ["CslibFrontier/Exam/A.lean"], None, scope="repo")
        self.assertEqual(len(full_fn), 1)
        self.assertEqual([(c.a.name, c.b.name, c.n) for c in sub_fn], [("exam_guil5", "bg_plain5", 5)])

        # 2. `max_copies` false-positive regression: two examined proofs with `«x=y»` plus 13 plain
        #    background proofs (> max_copies=12) must be suppressed identically in scoped and full modes.
        self.write(
            "CslibFrontier/Exam/A.lean",
            theorem("exam_a", body_with_local("«x=y»")),
            theorem("exam_b", body_with_local("«x=y»")),
        )
        for idx in range(13):
            self.write(f"CslibFrontier/Bg{idx}/B.lean", theorem(f"bg_{idx}", body_with_local("xy")))
        all_paths = sorted(
            str(p.relative_to(self.root)) for p in (self.root / "CslibFrontier").rglob("*.lean")
        )
        full_fp, _ = pc.find(self.root, all_paths, None, scope="repo", max_copies=12)
        sub_fp, _ = pc.find(self.root, ["CslibFrontier/Exam/A.lean"], None, scope="repo", max_copies=12)
        self.assertEqual(full_fp, [])
        self.assertEqual(sub_fp, [])

    def test_fast_strip_char_literal_newline_and_differential_parity_with_masks(self) -> None:
        # End-to-end regression: `'\n'` inside a Lean character literal must preserve its newline
        # in `_fast_strip_comments_strings` so scoped `find` matches full `find`.
        exam_body = (
            "  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ h)\n"
            "  rw [hk, Nat.add_comm, Nat.add_sub_cancel, Nat.add_zero] at h\n"
            "  have h1 := Nat.add_comm n 1\n"
            "  refine Nat.le_trans (Nat.le_add_right k 1) ?_\n"
            "  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate k true)))\n"
        )
        bg_body = (
            "  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ h)\n"
            "  rw [hk, Nat.add_comm, Nat.add_sub_cancel, Nat.add_zero] at h\n"
            "  have h1 := Nat.add_comm n 1 '\n' refine Nat.le_trans (Nat.le_add_right k 1) ?_\n"
            "  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate k true)))\n"
        )
        self.write("CslibFrontier/CharNl/Exam.lean", theorem("exam_t", exam_body))
        self.write("CslibFrontier/Other/BgCharNl.lean", theorem("bg_t", bg_body))
        full_found, _ = pc.find(
            self.root,
            ["CslibFrontier/CharNl/Exam.lean", "CslibFrontier/Other/BgCharNl.lean"],
            None,
            scope="repo",
        )
        sub_found, _ = pc.find(self.root, ["CslibFrontier/CharNl/Exam.lean"], None, scope="repo")
        self.assertEqual(len(full_found), 1)
        self.assertEqual([(c.a.name, c.b.name, c.n) for c in sub_found], [("exam_t", "bg_t", 5)])

        # Differential fuzz check: 5,000 random Lean-like snippets must produce identical per-line
        # `TOKEN_WORDS` streams (and identical unterminated-error outcomes) vs `masks(text)[1]`.
        rng = random.Random(12815)
        alphabet = [
            "a", "b", " ", "\n", "--", "/-", "-/", "'", '"', "\\", 'r"', 'r#"', '"#',
            "(", ")", "[", "]", ":=", "=>", "::", "«x:y»", "x", "\t", "0", "'a'", "'\\n'", "'\n'", "'\\''",
        ]
        for trial in range(5_000):
            txt = "".join(rng.choices(alphabet, k=rng.randint(1, 30)))
            try:
                _, ref = pc.masks(txt)
                ref_err = False
            except ValueError:
                ref = None
                ref_err = True
            fast = pc._fast_strip_comments_strings(txt)
            if ref_err:
                self.assertIsNone(fast, f"trial={trial} txt={txt!r}")
            else:
                self.assertIsNotNone(fast, f"trial={trial} txt={txt!r}")
                assert ref is not None and fast is not None
                self.assertEqual(
                    [pc.TOKEN_WORDS.findall(ln) for ln in fast.split("\n")],
                    [pc.TOKEN_WORDS.findall(ln) for ln in ref.split("\n")],
                    f"trial={trial} txt={txt!r}",
                )

    def test_generalize_and_fast_strip_adversarial_linear_scaling(self) -> None:
        t0 = time.perf_counter()
        pc.bound_names(pc.tokens("generalize " * 8_000))
        pc.bound_names(pc.tokens("generalize " + ", ".join(f"h{i} : f {i} = x{i}" for i in range(2_000))))
        pc._fast_strip_comments_strings("a /- b -/ " * 6_000 + '"hello \\"world\\"" ' * 2_000)
        self.assertLess(time.perf_counter() - t0, 1.0)

    def test_copy_across_directories_and_dir_scope(self) -> None:
        self.write("CslibFrontier/Area/A.lean", theorem("first", block()))
        self.write("CslibFrontier/Area/B.lean", theorem("second", block(indent="    ")))
        self.write("CslibFrontier/Other/C.lean", theorem("third", block()))
        self.assertEqual(self.pairs(scope="repo"),
                         [("first", "second"), ("first", "third"), ("second", "third")])
        self.assertEqual(self.pairs(scope="dir"), [("first", "second")])
        copy = self.find(scope="dir")[0]
        self.assertIn("(CslibFrontier/Area/B.lean, lines 8–12)", copy.text())
        cross = [c for c in self.find(scope="repo") if c.b.path == "CslibFrontier/Other/C.lean"]
        self.assertEqual(len(cross), 2)
        self.assertIn("(CslibFrontier/Other/C.lean, lines 8–12)", cross[0].text())

    def test_invalid_scope_raises(self) -> None:
        self.write("CslibFrontier/Area/A.lean", theorem("first", block()))
        with self.assertRaises(ValueError):
            self.find(scope="bogus")

    def test_cross_dir_negative_filtering_and_global_max_copies(self) -> None:
        # Common plumbing spread across distinct directories is suppressed by global `max_copies`.
        for i in range(4):
            self.write(f"CslibFrontier/Dir{i}/F.lean", theorem(f"t{i}", block()))
        self.assertEqual(len(self.pairs(scope="repo", max_copies=4)), 6)
        self.assertEqual(self.pairs(scope="repo", max_copies=3), [])
        # Trivial repetition across directories is not reported either.
        trivial = ("  intro x hx\n  simp only [Nat.add_zero, Nat.zero_add, Nat.add_comm, "
                   "Nat.mul_one]\n  simp only [Nat.one_mul, Nat.mul_comm] at hx\n  constructor\n"
                   "  · omega\n  · rfl\n  exact hx\n")
        self.write("CslibFrontier/Triv1/A.lean", theorem("triv1", trivial))
        self.write("CslibFrontier/Triv2/B.lean", theorem("triv2", trivial))
        self.assertEqual(self.pairs(scope="repo", max_copies=3), [])

    def test_subset_repo_scan_preserves_global_max_copies(self) -> None:
        # `Other/B.lean` shares both a rare block `rare` (2 copies total) and a common block
        # `block()` (4 copies across directories, exceeding `max_copies=3`) with examined
        # `Area/A.lean`. Scanning only `Area/A.lean` as examined must report `rare` without
        # resurrecting the globally over-cap `block()` in `Other/B.lean`.
        rare = ("  have hr := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) (Nat.le_refl 5)\n"
                "  rw [Nat.mul_comm, Nat.mul_one, Nat.add_zero] at hr\n"
                "  refine Nat.le_trans (Nat.le_of_lt hr) (Nat.le_succ 5)\n"
                "  exact Nat.le_succ_of_le (Nat.le_refl 5)\n")
        self.write("CslibFrontier/Area/A.lean", theorem("exam_rare", rare),
                   theorem("exam_common", block()))
        self.write("CslibFrontier/Other/B.lean", theorem("bg_rare", rare),
                   theorem("bg_common", block()))
        self.write("CslibFrontier/Extra1/C.lean", theorem("c_common", block()))
        self.write("CslibFrontier/Extra2/D.lean", theorem("d_common", block()))
        found, examined = pc.find(self.root, ["CslibFrontier/Area/A.lean"], None,
                                  scope="repo", max_copies=3)
        self.assertEqual(examined, 2)
        self.assertEqual([(c.a.name, c.b.name) for c in found], [("exam_rare", "bg_rare")])

    def test_subset_repo_scan_matches_full_scan_when_bg_precedes_exam(self) -> None:
        # When `bg_file < exam_file` alphabetically and one side binds `V` locally while the
        # other uses a section `variable`, `score()` is symmetric in `weight` and `substantive`
        # while `Copy.swapped()` reverses `renamed` without re-sorting. Sorting
        # `exam_proofs + bg_proofs` by path keeps subset `--base` mode identical to full-repo
        # scanning in `weight`, `substantive`, `renamed` ordering, and `reportable()` boundary
        # decisions.
        def body(lem1: str, lem2: str) -> str:
            return (f"  have h1 := accepts_mono V (Nat.le_of_lt_succ h)\n"
                    f"  rw [accepts_def V, {lem1}, Nat.add_sub_cancel] at h1\n"
                    f"  refine Nat.le_trans (bound_le V 1) (Nat.le_add_right 5 1)\n"
                    f"  have h2 := {lem2} V n\n"
                    f"  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate 3 true)))\n")

        bg_path = "CslibFrontier/Alpha/Bg.lean"
        exam_path = "CslibFrontier/Zeta/Exam.lean"
        # Cross-ordered constant renamings make `renamed` tuple ordering orientation-sensitive.
        self.write(bg_path, "variable (V : Verifier)\n\n"
                   + theorem("bg_thm", body("Nat.add_comm", "Nat.mul_assoc")))
        self.write(exam_path,
                   theorem("exam_thm", body("Nat.mul_comm", "Nat.add_assoc")).replace(
                       "(n : Nat)", "(V : Verifier) (n : Nat)"))

        full_all, _ = pc.find(self.root, [bg_path, exam_path], None, scope="repo")
        sub_all, _ = pc.find(self.root, [exam_path], None, scope="repo")
        self.assertEqual(len(full_all), 1)
        self.assertEqual(len(sub_all), 1)
        # In full scan, `bg_thm` is `a` and `exam_thm` is `b`; in subset scan, `exam_thm` is
        # swapped to `a`, so `sub_all[0]` must equal `full_all[0].swapped()` on every field.
        full_swapped = full_all[0].swapped()
        self.assertEqual(
            (sub_all[0].a.path, sub_all[0].a.name, sub_all[0].b.path, sub_all[0].b.name,
             sub_all[0].weight, sub_all[0].substantive, sub_all[0].renamed),
            (full_swapped.a.path, full_swapped.a.name, full_swapped.b.path, full_swapped.b.name,
             full_swapped.weight, full_swapped.substantive, full_swapped.renamed),
        )
        # `score()` is symmetric in `weight` and `substantive` (taking `min` of both sides), while
        # `Copy.swapped()` still reverses `renamed` without re-sorting; sorting `exam_proofs +
        # bg_proofs` by path keeps subset `--base` mode identical to full-repo scanning in `weight`,
        # `substantive`, `renamed` ordering, and `reportable()` boundary decisions.
        bg_proof = pc.scan_file((self.root / bg_path).read_text(), bg_path)[0]
        exam_proof = pc.scan_file((self.root / exam_path).read_text(), exam_path)[0]
        bg_first = pc.score(pc.Copy(bg_proof, exam_proof, 0, 0, 5))
        exam_first = pc.score(pc.Copy(exam_proof, bg_proof, 0, 0, 5))
        self.assertEqual(bg_first.weight, exam_first.weight)
        self.assertEqual(bg_first.substantive, exam_first.substantive)
        self.assertNotEqual(bg_first.swapped().renamed, exam_first.renamed)
        for boundary in (bg_first.weight, bg_first.weight + 1):
            full_b, _ = pc.find(self.root, [bg_path, exam_path], None, scope="repo",
                                min_weight=boundary)
            sub_b, _ = pc.find(self.root, [exam_path], None, scope="repo", min_weight=boundary)
            self.assertEqual(len(sub_b), len(full_b))
            self.assertEqual(
                [(c.a.path, c.b.path, c.weight, c.substantive, c.renamed) for c in sub_b],
                [(c.b.path, c.a.path, c.weight, c.substantive, c.swapped().renamed)
                 for c in full_b],
            )

    def test_renamed_constants(self) -> None:
        self.write("CslibFrontier/Area/A.lean", theorem("first", block()),
                   theorem("second", block(lemma="Nat.mul_comm")))
        self.write("CslibFrontier/Other/B.lean", theorem("third", block(lemma="Nat.mul_comm")))
        copy = [c for c in self.find() if c.a.name == "first" and c.b.name == "second"][0]
        self.assertEqual(copy.renamed, (("Nat.add_comm", "Nat.mul_comm"),))
        self.assertIn("with `Nat.add_comm` in place of `Nat.mul_comm`", copy.text())
        self.assertEqual(self.pairs(max_renamed=0, local_max_renamed=0), [("second", "third")])
        # With default `local_max_renamed=6`, `max_renamed=0` still filters cross-directory renames
        # while allowing local renamed twins.
        self.assertEqual(self.pairs(max_renamed=0), [("first", "second"), ("second", "third")])

    def test_section_variable_is_not_a_renaming(self) -> None:
        # `V` is a section `variable` in one file and a binder in the other; the copy's text is
        # identical, so `V.accepts` is not a renamed pair.
        uses = ("  have h1 := V.accepts_mono (Nat.le_of_lt_succ h)\n"
                "  rw [V.accepts_def, Nat.add_comm, Nat.add_sub_cancel] at h1\n"
                "  refine Nat.le_trans (V.bound_le 1) (Nat.le_add_right 5 1)\n"
                "  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate 3 true)))\n"
                "  exact absurd (Nat.lt_irrefl 0) (Nat.not_lt_zero 0)\n")
        self.write("CslibFrontier/Area/A.lean", "variable (V : Verifier)\n\n"
                   + theorem("first", uses))
        self.write("CslibFrontier/Area/B.lean",
                   theorem("second", uses).replace("(n : Nat)", "(V : Verifier) (n : Nat)"))
        copy, = self.find()
        self.assertEqual((copy.n, copy.renamed), (5, ()))
        self.assertNotIn("in place of", copy.text())

    def test_one_differing_line_is_bridged(self) -> None:
        tail = ("  have hq := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) (Nat.le_refl 5)\n"
                "  rw [Nat.mul_comm, Nat.mul_one] at hq\n"
                "  exact Nat.le_trans (Nat.le_of_lt hq) (Nat.le_succ 5)\n"
                "  refine Or.elim (Nat.lt_or_ge n 3) (fun _ => ?_) (fun _ => ?_)\n"
                "  exact Nat.le_succ_of_le (Nat.le_refl 5)\n")
        changed = tail.replace("have hq := Nat.lt_of_lt_of_le", "apply le_of_eq <|")
        self.write("CslibFrontier/Area/A.lean", theorem("first", block() + tail),
                   theorem("second", block() + changed))
        copy, = self.find()
        self.assertEqual((copy.n, copy.gaps), (10, 1))
        self.assertIn("1 line(s) differ", copy.text())

    def test_trivial_repetition_is_not_reported(self) -> None:
        trivial = ("  intro x hx\n  simp only [Nat.add_zero, Nat.zero_add, Nat.add_comm, "
                   "Nat.mul_one]\n  simp only [Nat.one_mul, Nat.mul_comm] at hx\n  constructor\n"
                   "  · omega\n  · rfl\n  exact hx\n")
        self.write("CslibFrontier/Area/A.lean", theorem("first", trivial),
                   theorem("second", trivial))
        self.assertEqual(self.pairs(), [])

    def test_short_or_light_blocks_are_not_reported(self) -> None:
        short = "".join(block().splitlines(keepends=True)[:3])
        self.write("CslibFrontier/Area/A.lean", theorem("first", short),
                   theorem("second", short))
        self.assertEqual(self.pairs(), [])
        # The first 3 lines of `block()` carry 2 + 2 + 3 = 7 non-keyword, non-local names/numerals.
        self.assertEqual(self.pairs(min_lines=3, min_weight=7), [("first", "second")])
        self.assertEqual(self.pairs(min_lines=3, min_weight=8), [])

    def test_keywords_and_tactics_excluded_from_weight(self) -> None:
        # Pure tactic/keyword scaffolding (`rcases`, `obtain`, `rfl`, `fun`, `revert`, `done`, ...)
        # carries zero weight and must not inflate a block above `min_weight`.
        for raw, local in (
            ("rcases a, b with ⟨⟨i, a⟩, ⟨_, b⟩⟩", {"a", "b", "i"}),
            ("obtain ⟨rfl, rfl, rfl⟩ : _ = _ ∧ _ = _ := ⟨h1, h2⟩", {"h1", "h2"}),
            ("(fun h => hab (h ▸ rfl)) (fun h => hac (h ▸ rfl)) (fun h => had (h ▸ rfl))",
             {"h", "hab", "hac", "had"}),
            ("revert x; intro y; split_ifs <;> omega", {"x", "y"}),
            ("try repeat first | done | sorry", set()),
        ):
            line = pc.Line(1, 1, pc.tokens(raw))
            pc.normalize(line, local)
            self.assertEqual(line.weight, 0, raw)
            self.assertFalse(line.substantive, raw)

        # `DAGSurgery.lean:154-159`-style keyword-heavy block (9× rfl + 6× fun) is dropped.
        dag_a = (
            "  rcases a, b, c, d with ⟨⟨i, a⟩, ⟨_, b⟩, ⟨_, c⟩, ⟨_, d⟩⟩\n"
            "  obtain ⟨rfl, rfl, rfl⟩ : _ = _ ∧ _ = _ ∧ _ = _ := ⟨hiab, hiac, hiad⟩\n"
            "  exact valid_pairFlip hM hf i\n"
            "    (fun h => hab (h ▸ rfl)) (fun h => hac (h ▸ rfl)) (fun h => had (h ▸ rfl))\n"
            "    (fun h => hbc (h ▸ rfl)) (fun h => hbd (h ▸ rfl)) (fun h => hcd (h ▸ rfl))\n"
            "    habf hcdf hacf hadf\n"
        )
        dag_b = dag_a.replace("valid_pairFlip", "not_valid_pairFlip")
        hdr = ("(a b c d : Nat) (hiab hiac hiad hab hac had hbc hbd hcd habf hcdf hacf hadf "
               "hM hf : Nat)")
        self.write("CslibFrontier/Dag/D.lean",
                   f"theorem t1 {hdr} : True := by\n{dag_a}\n",
                   f"theorem t2 {hdr} : True := by\n{dag_b}\n")
        self.assertEqual(self.pairs(), [])

    def test_score_is_symmetric_across_local_vs_section_variable(self) -> None:
        # Side A has a section variable `V` (higher per-line weight); side B binds `V` locally
        # (lower per-line weight, with one line dropping below `MIN_LINE_WEIGHT`). `score()` must
        # report `min(w_a, w_b)` and `min(sub_a, sub_b)` identically in both orientations.
        body = (
            "  have h1 := accepts_mono V (Nat.le_of_lt_succ h)\n"
            "  rw [accepts_def V, Nat.add_comm, Nat.add_sub_cancel] at h1\n"
            "  refine Nat.le_trans (bound_le V 1) (Nat.le_add_right 5 1)\n"
            "  have h2 := Nat.mul_assoc V n\n"
            "  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate 3 true)))\n"
        )
        a_proof = pc.scan_file(HEADER + "variable (V : Verifier)\n\n" + theorem("a", body),
                               "CslibFrontier/S/A.lean")[0]
        b_proof = pc.scan_file(HEADER + theorem("b", body).replace(
            "(n : Nat)", "(V : Verifier) (n : Nat)"), "CslibFrontier/S/B.lean")[0]
        ab = pc.score(pc.Copy(a_proof, b_proof, 0, 0, 5))
        ba = pc.score(pc.Copy(b_proof, a_proof, 0, 0, 5))
        self.assertEqual(ab.weight, ba.weight)
        self.assertEqual(ab.substantive, ba.substantive)
        self.assertEqual(ab.substantive, 4)  # side B's `have h2 := Nat.mul_assoc V n` has weight 1
        self.assertEqual(ab.weight, 17)
        for thresh in (17, 18):
            self.assertEqual(pc.reportable(ab, 4, thresh, 2), pc.reportable(ba, 4, thresh, 2))

    def test_repetitive_interior_run_and_per_proof_max_copies(self) -> None:
        # `VenkateswaranSAC1`-style 17-line verbatim copy: 12 consecutive identical-shape
        # `have h_i := getter_i hs` lines sandwiched between substantive header & footer lines,
        # plus 15 unrelated background proofs containing the same `have ? := ? ?` 4-line window
        # (so the interior window exceeds `max_copies=12` repo-wide). Both full-repo and subset
        # scans must still recover the full 17-line copy via seed-and-extend.
        sac_body = (
            "  have hs := fst eSacEval (encOption encBool)\n"
            "  have hr := snd eSacEval (encOption encBool)\n"
            + "".join(f"  have hf{i} := getter_{i} hs\n" for i in range(12))
            + "  have hrT := budget_finite (encC := encBool) (fun o : Option Bool => decide (o = some true)) hr\n"
            + "  have hrF := budget_finite (encC := encBool) (fun o : Option Bool => decide (o = some false)) hr\n"
            + "  have hHalt := sacStepHalt_inSpace false\n"
        )
        self.write("CslibFrontier/Sac/A.lean", theorem("sac_lo", sac_body))
        self.write("CslibFrontier/Sac/B.lean", theorem("sac_hi", sac_body))
        noise = "".join(f"  have hn{i} := other_{i} h\n" for i in range(6))
        for k in range(15):
            self.write(f"CslibFrontier/Noise{k}/N.lean", theorem(f"noise_{k}", noise))

        full_found = self.find(scope="repo", max_copies=12)
        self.assertEqual([(c.a.name, c.b.name, c.n) for c in full_found],
                         [("sac_lo", "sac_hi", 17)])
        sub_found, _ = pc.find(self.root, ["CslibFrontier/Sac/A.lean"], None,
                               scope="repo", max_copies=12)
        self.assertEqual([(c.a.name, c.b.name, c.n) for c in sub_found],
                         [("sac_lo", "sac_hi", 17)])

        # Two proofs that each repeat a non-constant 2-shape pair 8 times (16 raw occurrences of
        # the 4-line window across only 2 distinct proofs) stay under `max_copies=12`.
        alt = "".join(
            f"  have ha{i} := Nat.le_trans (Nat.le_add_right n {i}) (Nat.le_succ (n + {i}))\n"
            f"  rw [Nat.add_comm, Nat.mul_one] at ha{i}\n"
            for i in range(8)
        ) + "  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate n true)))\n"
        self.write("CslibFrontier/Rep/R.lean", theorem("rep_a", alt), theorem("rep_b", alt))
        self.assertIn(("rep_a", "rep_b"), self.pairs(scope="repo", max_copies=12))

    def test_periodic_alternating_proofs_stay_fast(self) -> None:
        # Per-proof spot capping prevents O(L^3) blowup on long periodic proofs (period >= 2)
        # while still catching genuine two-proof copies.
        body_1000 = "".join(
            f"  have ha{k} := Nat.le_trans (Nat.le_add_right n {k}) (Nat.le_succ (n + {k}))\n"
            f"  rw [Nat.add_comm, Nat.mul_one] at ha{k}\n"
            for k in range(500)
        ) + "  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate n true)))\n"
        p1 = pc.scan_file(HEADER + theorem("per1", body_1000), "CslibFrontier/Per/P1.lean")
        t0 = time.perf_counter()
        pc.select(p1, {"CslibFrontier/Per/P1.lean"}, None)
        self.assertLess(time.perf_counter() - t0, 0.5)

        body_600 = "".join(
            f"  have ha{k} := Nat.le_trans (Nat.le_add_right n {k}) (Nat.le_succ (n + {k}))\n"
            f"  rw [Nat.add_comm, Nat.mul_one] at ha{k}\n"
            for k in range(300)
        ) + "  exact Nat.succ_le_succ (Nat.zero_le (List.length (List.replicate n true)))\n"
        p2 = pc.scan_file(
            HEADER + theorem("per_a", body_600) + theorem("per_b", body_600),
            "CslibFrontier/Per/P2.lean",
        )
        t1 = time.perf_counter()
        found = pc.select(p2, {"CslibFrontier/Per/P2.lean"}, None)
        self.assertLess(time.perf_counter() - t1, 0.5)
        self.assertEqual([(c.a.name, c.b.name) for c in found], [("per_a", "per_b")])

    def test_self_copy_truncation_recomputes_gaps(self) -> None:
        # When a within-proof (`p == q`) run merges across a gap that lies past `i + d`,
        # truncating `n = min(end - i, d)` must NOT retain the out-of-span gap in `copy.gaps`.
        b = block()
        diff_line = "  apply le_of_eq (Nat.add_zero n)\n"
        src = HEADER + theorem("self_trunc", b + b + diff_line + b)
        proofs = pc.scan_file(src, "CslibFrontier/Self/S.lean")
        found = pc.select(proofs, {"CslibFrontier/Self/S.lean"}, None)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0].gaps, 0)
        self.assertNotIn("differ", found[0].text())

    def test_repeated_line_pattern_is_not_reported(self) -> None:
        facts = "".join(f"  have h{i} : Fits w {i} := Fits.of_le hfit (Nat.le_of_lt (by decide))\n"
                        for i in range(1, 9))
        self.write("CslibFrontier/Area/A.lean", theorem("first", facts),
                   theorem("second", facts))
        self.assertEqual(self.pairs(), [])

    def test_repetition_within_one_proof(self) -> None:
        self.write("CslibFrontier/Area/A.lean",
                   theorem("both", "  constructor\n  · " + block(indent="    ")[4:]
                           + "  · " + block(h="h", k="j", hk="hj", indent="    ")[4:]))
        found = self.find()
        self.assertEqual([(c.a.name, c.b.name, c.span("a"), c.span("b")) for c in found],
                         [("both", "both", (9, 13), (14, 18))])

    def test_common_plumbing_is_skipped(self) -> None:
        self.write("CslibFrontier/Area/A.lean",
                   *(theorem(f"t{i}", block()) for i in range(4)))
        self.assertEqual(len(self.pairs()), 6)
        self.assertEqual(self.pairs(max_copies=3), [])

    def test_local_symmetry_twin_pass_same_file_and_same_dir_without_cross_dir_flood(self) -> None:
        lo = twin_block("xLo", "minBound", "leftStep", "loLemma", "loClose")
        hi = twin_block("xHi", "maxBound", "rightStep", "hiLemma", "hiClose")
        # 5 differing non-local identifiers: exceeds repo-wide max_renamed=2, within local 6.
        self.write("CslibFrontier/Area/A.lean", theorem("lo_thm", lo), theorem("hi_same_file", hi))
        self.write("CslibFrontier/Area/B.lean", theorem("hi_same_dir", hi))
        self.write("CslibFrontier/Other/C.lean", theorem("hi_other_dir", hi))

        # Default repo scan: catches same-file & same-dir mirrored twins (5 renames),
        # does NOT report cross-directory 5-rename pair (lo_thm, hi_other_dir).
        repo_pairs = self.pairs(scope="repo")
        self.assertIn(("hi_same_file", "lo_thm"), repo_pairs)
        self.assertIn(("hi_same_dir", "lo_thm"), repo_pairs)
        self.assertNotIn(("hi_other_dir", "lo_thm"), repo_pairs)

        # Subset repo scan (examining only A.lean) matches the same policy.
        sub_found, _ = pc.find(self.root, ["CslibFrontier/Area/A.lean"], None, scope="repo")
        sub_pairs = sorted(tuple(sorted((c.a.name, c.b.name))) for c in sub_found)
        self.assertIn(("hi_same_file", "lo_thm"), sub_pairs)
        self.assertIn(("hi_same_dir", "lo_thm"), sub_pairs)
        self.assertNotIn(("hi_other_dir", "lo_thm"), sub_pairs)

        # `--scope dir` applies the same local threshold.
        dir_pairs = self.pairs(scope="dir")
        self.assertIn(("hi_same_file", "lo_thm"), dir_pairs)
        self.assertIn(("hi_same_dir", "lo_thm"), dir_pairs)
        self.assertNotIn(("hi_other_dir", "lo_thm"), dir_pairs)

        # Disabling with local_max_renamed=0 (or negative) suppresses both 5-rename twin pairs.
        for disabled in (0, -1):
            disabled_pairs = self.pairs(scope="repo", local_max_renamed=disabled)
            self.assertNotIn(("hi_same_file", "lo_thm"), disabled_pairs)
            self.assertNotIn(("hi_same_dir", "lo_thm"), disabled_pairs)

        # Mirrored branches within a single proof are also caught locally and disabled with 0.
        self.write("CslibFrontier/Single/S.lean",
                   theorem("both", "  constructor\n  · " + lo[2:] + "  · " + hi[2:]))
        self.assertIn(("both", "both"), self.pairs(scope="repo"))
        self.assertNotIn(("both", "both"), self.pairs(scope="repo", local_max_renamed=0))

        # 7 differing identifiers exceeds local_max_renamed=6 even in the same file,
        # and raising max_renamed=7 above local_max_renamed=6 still admits it.
        seven_a = (
            "  obtain ⟨k, hk⟩ := bA (cA h)\n"
            "  rw [hk, lA, sA] at h\n"
            "  refine Nat.le_trans (vA k 1) ?_\n"
            "  exact clA (dA (List.length (List.replicate k true)))\n"
            "  exact absurd (Nat.lt_irrefl 0) (Nat.not_lt_zero 0)\n"
        )
        seven_b = (
            "  obtain ⟨k, hk⟩ := bB (cB h)\n"
            "  rw [hk, lB, sB] at h\n"
            "  refine Nat.le_trans (vB k 1) ?_\n"
            "  exact clB (dB (List.length (List.replicate k true)))\n"
            "  exact absurd (Nat.lt_irrefl 0) (Nat.not_lt_zero 0)\n"
        )
        self.write("CslibFrontier/Seven/S.lean", theorem("s_a", seven_a), theorem("s_b", seven_b))
        self.assertNotIn(("s_a", "s_b"), self.pairs(scope="repo"))
        self.assertIn(("s_a", "s_b"), self.pairs(scope="repo", max_renamed=7))

    def test_local_twin_pass_deduplicates_primary_candidates(self) -> None:
        self.write("CslibFrontier/Area/A.lean", theorem("first", block()),
                   theorem("second", block(lemma="Nat.mul_comm")))
        found = self.find(scope="repo", local_max_renamed=6)
        self.assertEqual([(c.a.name, c.b.name) for c in found], [("first", "second")])

    def test_local_twin_pass_prefers_largest_block_and_records_others(self) -> None:
        # When the same two proofs share both a smaller primary block (<=2 renames) and a larger
        # local twin block (6 renames), the pair is reported once with the larger block first and
        # the smaller block recorded in `others`.
        def small_block(lem: str) -> str:
            return (
                f"  have hs := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) (Nat.le_refl 5)\n"
                f"  rw [{lem}, Nat.mul_one, Nat.add_zero] at hs\n"
                "  refine Nat.le_trans (Nat.le_of_lt hs) (Nat.le_succ 5)\n"
                "  exact Nat.le_succ_of_le (Nat.le_refl 5)\n"
            )

        lo = twin_block("xLo", "minBound", "leftStep", "loLemma", "loClose")
        hi = twin_block("xHi", "maxBound", "rightStep", "hiLemma", "hiClose")
        extra_lo = (
            "  have hz := loExtra (Nat.le_of_lt_succ h)\n"
            "  rw [loLemma, leftStep] at hz\n"
            "  exact loClose (Nat.zero_le (List.length (List.replicate n true)))\n"
        )
        extra_hi = (
            "  have hz := hiExtra (Nat.le_of_lt_succ h)\n"
            "  rw [hiLemma, rightStep] at hz\n"
            "  exact hiClose (Nat.zero_le (List.length (List.replicate n true)))\n"
        )
        sep_a = "  have hsep : 0 < 1 := Nat.one_pos\n  clear hsep\n"
        sep_b = "  by_cases hzero : n = 0\n  · simp [hzero]\n"
        self.write("CslibFrontier/Combined/C.lean",
                   theorem("left_big", small_block("Nat.add_comm") + sep_a + lo + extra_lo),
                   theorem("right_big", small_block("Nat.mul_comm") + sep_b + hi + extra_hi))
        found = self.find(scope="repo", local_max_renamed=6)
        self.assertEqual([(c.a.name, c.b.name) for c in found], [("left_big", "right_big")])
        self.assertEqual(len(found[0].renamed), 6)
        self.assertEqual(len(found[0].others), 1)
        self.assertEqual(found[0].others[0].renamed, (("Nat.add_comm", "Nat.mul_comm"),))


class ChangedLinesTests(unittest.TestCase):
    def test_new_copy_of_an_old_block(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)

            def git(*args: str) -> None:
                subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)

            def write(rel: str, *theorems: str) -> None:
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text(HEADER + "\n".join(theorems), encoding="utf-8")

            git("init", "-q", "-b", "main")
            git("config", "user.name", "Fixture")
            git("config", "user.email", "fixture@example.invalid")
            git("config", "color.ui", "always")
            # Old repetition between two untouched proofs.
            write("CslibFrontier/Area/Old.lean", theorem("old_one", block()),
                  theorem("old_two", block(k="m", hk="hm")))
            write("CslibFrontier/Area/Other.lean",
                  theorem("other", "  exact Nat.le_of_lt (Nat.lt_succ_of_lt h)"))
            git("add", ".")
            git("commit", "-q", "-m", "base")
            git("checkout", "-q", "-b", "topic")
            write("CslibFrontier/Area/Other.lean",
                  theorem("other", "  exact Nat.le_of_lt (Nat.lt_succ_of_lt h)"),
                  theorem("fresh", block(k="j", hk="hj")))
            git("commit", "-qam", "copy")

            changed = pc.changed_ranges(root, "main")
            self.assertEqual(changed, {"CslibFrontier/Area/Other.lean": [(9, 16)]})
            found, examined = pc.find(root, sorted(changed), changed)
            self.assertEqual(examined, 2)
            self.assertEqual(sorted((c.a.name, c.b.name) for c in found),
                             [("fresh", "old_one"), ("fresh", "old_two")])
            self.assertTrue(all(c.a.path.endswith("Other.lean") for c in found))

            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(pc.main(["--base", "main", "--root", tmp, "--github"]), 0)
            text = out.getvalue()
            self.assertIn("2 candidate pair(s) of repeated proof blocks in the 2 proofs", text)
            self.assertIn("::notice file=CslibFrontier/Area/Other.lean,line=11,endLine=15,"
                          "title=Possible repeated proof block::`fresh`", text)
            self.assertNotIn("`old_one` (lines", text)

    def test_new_copy_of_old_block_in_another_directory(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)

            def git(*args: str) -> None:
                subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)

            def write(rel: str, *theorems: str) -> None:
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text(HEADER + "\n".join(theorems), encoding="utf-8")

            git("init", "-q", "-b", "main")
            git("config", "user.name", "Fixture")
            git("config", "user.email", "fixture@example.invalid")
            # Untouched cross-directory repetition in base must not be reported.
            write("CslibFrontier/AreaA/Old.lean", theorem("old_a", block()))
            write("CslibFrontier/AreaB/Old.lean", theorem("old_b", block(k="m", hk="hm")))
            write("CslibFrontier/AreaC/Topic.lean",
                  theorem("existing", "  exact Nat.le_of_lt (Nat.lt_succ_of_lt h)"))
            git("add", ".")
            git("commit", "-q", "-m", "base")
            git("checkout", "-q", "-b", "topic")
            write("CslibFrontier/AreaC/Topic.lean",
                  theorem("existing", "  exact Nat.le_of_lt (Nat.lt_succ_of_lt h)"),
                  theorem("fresh_c", block(k="j", hk="hj")))
            git("commit", "-qam", "cross-dir copy")

            # Default (`--scope repo`) finds cross-directory clones and skips untouched old ones.
            out_repo = io.StringIO()
            with contextlib.redirect_stdout(out_repo):
                self.assertEqual(pc.main(["--base", "main", "--root", tmp, "--github"]), 0)
            repo_text = out_repo.getvalue()
            self.assertIn("2 candidate pair(s) of repeated proof blocks in the 2 proofs", repo_text)
            self.assertIn("CslibFrontier/AreaA/Old.lean, lines 8–12", repo_text)
            self.assertIn("CslibFrontier/AreaB/Old.lean, lines 8–12", repo_text)
            self.assertIn("::notice file=CslibFrontier/AreaC/Topic.lean,line=11,endLine=15,"
                          "title=Possible repeated proof block::`fresh_c`", repo_text)
            self.assertNotIn("`old_a` (lines", repo_text)

            # `--scope dir` preserves single-directory behavior (no hit in AreaC alone).
            out_dir = io.StringIO()
            with contextlib.redirect_stdout(out_dir):
                self.assertEqual(
                    pc.main(["--base", "main", "--root", tmp, "--scope", "dir"]), 0)
            self.assertIn("No repeated proof block in the 2 proofs examined.", out_dir.getvalue())


class ReportTests(unittest.TestCase):
    def copy(self) -> pc.Copy:
        lines = [pc.Line(10 + k, 10 + k, []) for k in range(4)]
        a = pc.Proof("CslibFrontier/A.lean", "alpha", 9, lines)
        b = pc.Proof("CslibFrontier/B.lean", "beta", 19, [pc.Line(20 + k, 20 + k, [])
                                                          for k in range(4)])
        return pc.Copy(a, b, 0, 0, 4, renamed=(("size", "wireCount"),), weight=20)

    def test_markdown(self) -> None:
        text = pc.markdown([self.copy()] * 3, 7, 2)
        self.assertIn("3 candidate pair(s) of repeated proof blocks in the 7 proofs examined. "
                      "The first 2 are listed. These are candidates, not findings.", text)
        self.assertEqual(text.count("\n- CslibFrontier/A.lean:10: `alpha` (lines 10–13) and "
                                    "`beta` (CslibFrontier/B.lean, lines 20–23) share 4 tactic "
                                    "lines, alike up to local names, with `size` in place of "
                                    "`wireCount`."), 2)
        self.assertIn("No repeated proof block in the 7 proofs examined.", pc.markdown([], 7, 2))

    def test_annotations_are_escaped(self) -> None:
        line, = pc.annotations([self.copy()], 10)
        self.assertTrue(line.startswith("::notice file=CslibFrontier/A.lean,line=10,endLine=13,"
                                        "title=Possible repeated proof block::`alpha`"))
        copy = self.copy()
        copy.a.path = "CslibFrontier/A,b:c.lean"
        self.assertIn("file=CslibFrontier/A%2Cb%3Ac.lean,", pc.annotations([copy], 10)[0])


class DriverTests(unittest.TestCase):
    def run_main(self, *argv: str) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = pc.main(list(argv))
        return code, out.getvalue()

    def test_bad_base_does_not_fail(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(["git", "init", "-q"], cwd=tmp, check=True)
            code, out = self.run_main("--base", "no-such-ref", "--root", tmp)
        self.assertEqual(code, 0)
        self.assertIn("Repeated-proof-block notice skipped: the tool failed", out)

    def test_failure_goes_to_the_summary(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier/A.lean").write_text("theorem t : True := trivial\n")
            summary = root / "summary.md"
            with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary)}), \
                    mock.patch.object(pc, "find", side_effect=RuntimeError("boom")):
                code, out = self.run_main("--all", "--root", tmp, "--github")
            self.assertEqual(code, 0)
            self.assertIn("skipped: the tool failed (boom)", out)
            self.assertIn("skipped: the tool failed (boom)", summary.read_text())

    def test_all_and_nothing_changed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            code, out = self.run_main("--all", "--root", tmp)
            self.assertEqual(code, 0)
            self.assertIn("no `CslibFrontier/` file added or modified", out)
            root = pathlib.Path(tmp)
            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier/A.lean").write_text(
                HEADER + theorem("first", block()) + theorem("second", block()))
            code, out = self.run_main("--all", "--root", tmp)
            self.assertEqual(code, 0)
            self.assertIn("1 candidate pair(s) of repeated proof blocks in the 2 proofs", out)

    def test_cli_local_max_renamed_flag(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "CslibFrontier/Area").mkdir(parents=True)
            (root / "CslibFrontier/Area/A.lean").write_text(
                HEADER
                + theorem("lo_thm", twin_block("xLo", "minBound", "leftStep", "loLemma", "loClose"))
                + theorem("hi_thm", twin_block("xHi", "maxBound", "rightStep", "hiLemma", "hiClose")),
                encoding="utf-8",
            )
            code_on, out_on = self.run_main("--all", "--root", tmp)
            self.assertEqual(code_on, 0)
            self.assertIn("1 candidate pair(s) of repeated proof blocks in the 2 proofs", out_on)
            code_off, out_off = self.run_main("--all", "--root", tmp, "--local-max-renamed", "0")
            self.assertEqual(code_off, 0)
            self.assertIn("No repeated proof block in the 2 proofs examined.", out_off)

    def test_native_backslash_separators_respect_directory_boundaries(self) -> None:
        lo = twin_block("xLo", "minBound", "leftStep", "loLemma", "loClose")
        hi = twin_block("xHi", "maxBound", "rightStep", "hiLemma", "hiClose")
        a_src = HEADER + theorem("lo_thm", lo)
        b_same_dir_src = HEADER + theorem("hi_same_dir", hi)
        b_other_dir_src = HEADER + theorem("hi_other_dir", hi)

        # Direct select() with Windows backslash paths (e.g. native Windows `str(Path)`):
        # cross-directory 5-rename pair must NOT get the local threshold; same-directory MUST.
        proofs = (
            pc.scan_file(a_src, r"CslibFrontier\Area\A.lean")
            + pc.scan_file(b_same_dir_src, r"CslibFrontier\Area\B.lean")
            + pc.scan_file(b_other_dir_src, r"CslibFrontier\Other\B.lean")
        )
        found = pc.select(
            proofs,
            {r"CslibFrontier\Area\A.lean"},
            {r"CslibFrontier\Area\A.lean": None},
        )
        pair_names = sorted(tuple(sorted((c.a.name, c.b.name))) for c in found)
        self.assertEqual(pair_names, [("hi_same_dir", "lo_thm")])

        # Also exercise find() when callers pass Windows-style backslash paths.
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "CslibFrontier/Area").mkdir(parents=True)
            (root / "CslibFrontier/Other").mkdir(parents=True)
            (root / "CslibFrontier/Area/A.lean").write_text(a_src, encoding="utf-8")
            (root / "CslibFrontier/Other/B.lean").write_text(b_other_dir_src, encoding="utf-8")
            found_cross, examined = pc.find(
                root,
                [r"CslibFrontier\Area\A.lean", r"CslibFrontier\Other\B.lean"],
                {r"CslibFrontier\Area\A.lean": None},
                scope="repo",
            )
            self.assertEqual(examined, 2)
            self.assertEqual(found_cross, [])
            (root / "CslibFrontier/Area/B.lean").write_text(b_same_dir_src, encoding="utf-8")
            found_same, _ = pc.find(
                root,
                [r"CslibFrontier\Area\A.lean"],
                {r"CslibFrontier\Area\A.lean": None},
                scope="dir",
            )
            self.assertEqual(
                sorted(tuple(sorted((c.a.name, c.b.name))) for c in found_same),
                [("hi_same_dir", "lo_thm")],
            )


if __name__ == "__main__":
    unittest.main()
