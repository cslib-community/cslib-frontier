"""Unit tests for scripts/check_quality_pass.py."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_quality_pass as cqp  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
POST_CUTOFF = "2026-12-05T12:00:00Z"
PRE_CUTOFF = "2026-12-04T14:54:55Z"  # e.g. #11001, before #10911 mergedAt 14:55:22Z

CLEAN_BODY = """\
Summary of the theorem.

Quality pass:
- Q1 Reuse (Mathlib / CSLib / CslibFrontier): changed — reused `Foo.bar`.
- Q2 Shipped tactics & combinators: checked — used `wram_simp`.
- Q3 Hypotheses, generality & boundary values: checked — verified `n = 0`.
- Q4 Proof structure, symmetry, length & imports: declined — not run.
- Q5 Public surface, callers & faithfulness: n/a — internal refactor.
"""


def _init_repo(path: Path, files: dict[str, str]) -> str:
    env = {
        **os.environ,
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
    }
    subprocess.run(["git", "init", "-q"], cwd=path, check=True, env=env)
    for rel, content in files.items():
        target = path / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
    subprocess.run(["git", "add", "."], cwd=path, check=True, env=env)
    subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "-qm", "base"],
                   cwd=path, check=True, env=env)
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()


def _commit_changes(path: Path, write: dict[str, str] | None = None,
                    delete: tuple[str, ...] = ()) -> None:
    env = {
        **os.environ,
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
    }
    for rel, content in (write or {}).items():
        target = path / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
    for rel in delete:
        (path / rel).unlink()
    subprocess.run(["git", "add", "-A"], cwd=path, check=True, env=env)
    subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "-qm", "change"],
                   cwd=path, check=True, env=env)


class TimestampAndPathTests(unittest.TestCase):
    def test_cutoff_handles_z_offsets_and_boundary(self):
        self.assertFalse(cqp.is_post_cutoff(PRE_CUTOFF))
        self.assertFalse(cqp.is_post_cutoff(cqp.TEMPLATE_CUTOFF))
        self.assertFalse(cqp.is_post_cutoff("2026-12-04T14:55:22+00:00"))
        self.assertTrue(cqp.is_post_cutoff("2026-12-04T14:55:23Z"))
        self.assertTrue(cqp.is_post_cutoff("2026-12-04T14:55:23+00:00"))
        self.assertTrue(cqp.is_post_cutoff("2026-12-04T09:55:23-05:00"))
        self.assertFalse(cqp.is_post_cutoff("2026-12-04T09:55:22-05:00"))

    def test_library_path_scoping(self):
        self.assertTrue(cqp.is_library_path("CslibFrontier/Init.lean"))
        self.assertTrue(cqp.is_library_path("CslibFrontier/A/B.lean"))
        self.assertFalse(cqp.is_library_path("CslibFrontier.lean"))
        self.assertFalse(cqp.is_library_path("CslibFrontier/README.md"))
        self.assertFalse(cqp.is_library_path("CslibFrontierTests/Foo.lean"))
        self.assertFalse(cqp.is_library_path("CslibFrontierResults/Foo.lean"))
        self.assertFalse(cqp.is_library_path("scripts/check_quality_pass.py"))
        self.assertFalse(cqp.is_library_path("manual/workflows/contributing.md"))


class BodyParsingTests(unittest.TestCase):
    def test_clean_plain_body(self):
        rep = cqp.check_body(CLEAN_BODY)
        self.assertFalse(rep.has_findings)
        self.assertFalse(rep.needs_notice)
        self.assertEqual(rep.missing_items, ())
        self.assertEqual(rep.placeholder_items, ())
        self.assertEqual(rep.missing_status_items, ())

    def test_clean_real_world_formatting_variants(self):
        bold_and_code = (
            "## `Quality pass:`\r\n\r\n"
            "- **Q1 (reuse):** `checked` — reused helper.\r\n"
            "* **Q2 Tactics:** **CHANGED** - used `polytime`.\r\n"
            "1. [x] q3 Hypotheses — N/A, no extra guards.\r\n"
            "Q4 Proof structure. Declined. Skipped length check.\r\n"
            "- Q5 Public surface (see `policy/taste.md`): … changed / checked — stays private.\r\n"
        )
        rep = cqp.check_body(bold_and_code)
        self.assertFalse(rep.needs_notice, rep)

    def test_clean_multiline_and_heading_items(self):
        body = """\
**Quality pass** (Q1–Q5):

- Q1 Reuse:
  - `checked` — reuses `Foo.bar`.
  - No duplicates reported.

- Q2 Tactics:
  **changed** — replaced manual steps with `ring`.

### Q3 Hypotheses
checked — boundary `0` tested.

- Q4 Proof structure:
  - n/a — 5-line lemma.

- Q5 Public surface:
  Checked — minimal exports.

## Validation
All green.
"""
        rep = cqp.check_body(body)
        self.assertFalse(rep.needs_notice, rep)

    def test_literal_pr_template_flags_all_placeholders(self):
        # Crucially exercises `def := by` inside Q4's parenthetical prompt!
        template = (REPO / ".github/pull_request_template.md").read_text(encoding="utf-8")
        rep = cqp.check_body(template)
        self.assertFalse(rep.missing_block)
        self.assertEqual(rep.missing_items, ())
        self.assertEqual(rep.placeholder_items, ("Q1", "Q2", "Q3", "Q4", "Q5"))
        self.assertEqual(rep.missing_status_items, ())
        self.assertTrue(rep.has_findings)

    def test_missing_block_and_prose_mention(self):
        body = (
            "This PR adds a concise 5-line `Quality pass:` (Q1–Q5) prompt to the template.\n"
            "No actual block follows.\n"
        )
        rep = cqp.check_body(body)
        self.assertTrue(rep.missing_block)
        self.assertEqual(rep.missing_items, ("Q1", "Q2", "Q3", "Q4", "Q5"))
        self.assertTrue(rep.has_findings)

    def test_partial_block_missing_q4(self):
        body = """\
Quality pass:
- Q1 Reuse: checked — ok.
- Q2 Tactics: checked — ok.
- Q3 Hypotheses: checked — ok.
- Q5 Public surface: checked — ok.

## Validation
- Q4 is mentioned in another section and must not count.
"""
        rep = cqp.check_body(body)
        self.assertFalse(rep.missing_block)
        self.assertEqual(rep.missing_items, ("Q4",))
        self.assertEqual(rep.placeholder_items, ())
        self.assertTrue(rep.has_findings)

    def test_placeholder_comments_tokens_and_bare_labels(self):
        body = """\
Quality pass:
- Q1 Reuse: <!-- replace with status and note -->
- Q2 Shipped tactics & combinators: TODO
- Q3 Hypotheses: ...
- Q4 Proof structure, symmetry, length & imports.
- Q5:
"""
        rep = cqp.check_body(body)
        self.assertFalse(rep.missing_block)
        self.assertEqual(rep.missing_items, ())
        self.assertEqual(rep.placeholder_items, ("Q1", "Q2", "Q3", "Q4", "Q5"))
        self.assertTrue(rep.has_findings)

    def test_unlabelled_prose_sentence_not_placeholder(self):
        body = """\
Quality pass:
- Q1 reuses existing lemmas.
- Q2 uses `wram_simp`.
- Q3 handles empty input. Checked the empty list in sentence two.
- Q4 split helper cleanly.
- Q5 exports one theorem.
"""
        rep = cqp.check_body(body)
        self.assertFalse(rep.has_findings)
        self.assertEqual(rep.missing_status_items, ("Q1", "Q2", "Q3", "Q4", "Q5"))
        self.assertTrue(rep.needs_notice)

    def test_missing_status_tags_modeled_on_11315(self):
        body = """\
## `Quality pass:`

- Q1 Reuse. Uses the existing functional decoder.
- Q2 Tactics and combinators. The table uses `foldlWith`.
- Q3 Hypotheses and boundaries. Applies to all inputs. Checked the empty list.
- Q4 Proof structure and length. Fold state tracks budget.
- Q5 Public surface and callers. Exports two certificates.
"""
        rep = cqp.check_body(body)
        self.assertFalse(rep.has_findings)
        self.assertEqual(rep.missing_status_items, ("Q1", "Q2", "Q3", "Q4", "Q5"))
        self.assertTrue(rep.needs_notice)

    def test_non_template_status_tag_gets_gentle_note_only(self):
        body = """\
Quality pass:
- Q1 Reuse: pass — reuses `Foo`.
- Q2 Tactics: checked — ok.
- Q3 Hypotheses: checked — ok.
- Q4 Proof structure: checked — ok.
- Q5 Public surface: checked — ok.
"""
        rep = cqp.check_body(body)
        self.assertFalse(rep.has_findings)
        self.assertEqual(rep.missing_status_items, ("Q1",))

    def test_fenced_and_commented_blocks_ignored(self):
        fenced_bt = f"Example:\n```markdown\n{CLEAN_BODY}```\n"
        fenced_tilde = f"Example:\n~~~\n{CLEAN_BODY}~~~\n"
        unclosed = f"Example:\n````markdown\n{CLEAN_BODY}"
        commented = f"<!--\n{CLEAN_BODY}\n-->\n"
        for sample in (fenced_bt, fenced_tilde, unclosed, commented):
            with self.subTest(sample=sample[:20]):
                self.assertTrue(cqp.check_body(sample).missing_block)

    def test_comment_opener_inside_fence_does_not_swallow_real_block(self):
        body = f"```html\n<!-- literal opener\n```\n\n{CLEAN_BODY}"
        rep = cqp.check_body(body)
        self.assertFalse(rep.needs_notice, rep)

    def test_multiple_blocks_uses_newest_last_block(self):
        old = "Quality pass:\n- Q1: …\n"
        rep = cqp.check_body(old + "\n" + CLEAN_BODY)
        self.assertFalse(rep.needs_notice, rep)

    def test_status_with_empty_or_placeholder_payload_flagged(self):
        bad_q1_lines = [
            "- Q1 Reuse: checked — TODO",
            "- Q1 Reuse: checked — TBD",
            "- Q1 Reuse: checked - FIXME",
            "- Q1 Reuse: checked – XXX",
            "- Q1 Reuse: checked: pending",
            "- Q1 Reuse: checked; ...",
            "- Q1 Reuse: checked, …",
            "- Q1 Reuse: checked TODO",
            "- Q1 Reuse: checked —",
            "- Q1 Reuse: checked — <!-- comment -->",
            "- Q1 Reuse: checked — <...>",
            "- Q1 Reuse: checked — <1-2 sentence note>",
            "- Q1 Reuse: **checked:** `TODO`",
            "- Q1 Reuse: changed / checked — TODO",
            "- Q1 Reuse: checked",
            "- Q1 Reuse: n/a",
            "- Q1 Reuse: pass: ...",
            "- Q1 Reuse: pass — TODO",
            "- Q1 Reuse: pass —",
            "- Q1 Reuse:\n  - `checked` — TODO",
        ]
        tail = (
            "- Q2 Tactics: checked — ok.\n"
            "- Q3 Hypotheses: checked — ok.\n"
            "- Q4 Proof structure: declined — not run.\n"
            "- Q5 Public surface: n/a — internal refactor.\n"
        )
        for q1 in bad_q1_lines:
            with self.subTest(q1=q1):
                body = f"Quality pass:\n{q1}\n{tail}"
                rep = cqp.check_body(body)
                self.assertEqual(rep.missing_items, (), rep)
                self.assertEqual(rep.placeholder_items, ("Q1",), rep)
                self.assertTrue(rep.has_findings, rep)
                buf = io.StringIO()
                with mock.patch.object(sys, "stdin", io.StringIO(body)), redirect_stdout(buf):
                    code = cqp.main(["--file", "-", "--strict"])
                self.assertEqual(code, 1, q1)

    def test_status_with_short_real_explanation_accepted(self):
        template_ok = [
            "- Q1 Reuse: declined — not run",
            "- Q1 Reuse: checked — 0 unused",
            "- Q1 Reuse: n/a — no defs",
            "- Q1 Reuse: checked — <https://example.com/pr/1>",
            "- Q1 Reuse: checked —\n  Reused `Foo.bar`.",
        ]
        informal_ok = [
            "- Q1 Reuse: pass — none found",
            "- Q1 Reuse: pass — clean",
            "- Q1 Reuse: cleaned — dropped Foo",
        ]
        tail = (
            "- Q2 Tactics: checked — ok.\n"
            "- Q3 Hypotheses: checked — ok.\n"
            "- Q4 Proof structure: declined — not run.\n"
            "- Q5 Public surface: n/a — no defs.\n"
        )
        for q1 in template_ok:
            with self.subTest(q1=q1):
                body = f"Quality pass:\n{q1}\n{tail}"
                rep = cqp.check_body(body)
                self.assertFalse(rep.needs_notice, rep)
                buf = io.StringIO()
                with mock.patch.object(sys, "stdin", io.StringIO(body)), redirect_stdout(buf):
                    code = cqp.main(["--file", "-", "--strict"])
                self.assertEqual(code, 0, q1)
        for q1 in informal_ok:
            with self.subTest(q1=q1):
                body = f"Quality pass:\n{q1}\n{tail}"
                rep = cqp.check_body(body)
                self.assertFalse(rep.has_findings, rep)
                self.assertEqual(rep.missing_status_items, ("Q1",), rep)
                buf = io.StringIO()
                with mock.patch.object(sys, "stdin", io.StringIO(body)), redirect_stdout(buf):
                    code = cqp.main(["--file", "-", "--strict"])
                self.assertEqual(code, 0, q1)

    def test_indented_continuation_headings_and_rules_keep_block_open(self):
        direct = """\
Quality pass:
- Q1 Reuse: checked — reused `Foo.bar`.
  #### Details
  Verified against `Bar.baz`.
- Q2 Tactics: checked — ok.
- Q3 Hypotheses: checked — ok.
- Q4 Proof structure: declined — not run.
- Q5 Public surface: n/a — internal refactor.
"""
        after_blank = """\
Quality pass:
- Q1 Reuse: checked — reused `Foo.bar`.

  #### Details

  Verified against `Bar.baz`.

    ### Subnote
    Checked private siblings too.

  Setext subheading
  -----------------
  Extra note.

  ---
  More note.

- Q2 Tactics: checked — ok.
- Q3 Hypotheses: checked — ok.
- Q4 Proof structure: declined — not run.
- Q5 Public surface: n/a — internal refactor.
"""
        for label, body in (("direct", direct), ("after_blank", after_blank)):
            with self.subTest(label=label):
                rep = cqp.check_body(body)
                self.assertFalse(rep.needs_notice, rep)
                buf = io.StringIO()
                with mock.patch.object(sys, "stdin", io.StringIO(body)), redirect_stdout(buf):
                    code = cqp.main(["--file", "-", "--strict"])
                self.assertEqual(code, 0, label)

    def test_top_level_headings_still_end_block(self):
        for heading in ("## Validation", "### Testing", "#### Next"):
            with self.subTest(heading=heading):
                body = (
                    "Quality pass:\n"
                    "- Q1 Reuse: checked — ok.\n"
                    f"{heading}\n"
                    "- Q2 Tactics: checked — ok.\n"
                    "- Q3 Hypotheses: checked — ok.\n"
                    "- Q4 Proof structure: checked — ok.\n"
                    "- Q5 Public surface: checked — ok.\n"
                )
                rep = cqp.check_body(body)
                self.assertEqual(rep.missing_items, ("Q2", "Q3", "Q4", "Q5"), rep)
                self.assertTrue(rep.has_findings, rep)

        setext_end = """\
Quality pass
============
- Q1 Reuse: checked — ok.
- Q2 Tactics: checked — ok.
- Q3 Hypotheses: checked — ok.
- Q5 Public surface: checked — ok.

Validation
==========
- Q4 mentioned here must not count.
"""
        rep = cqp.check_body(setext_end)
        self.assertEqual(rep.missing_items, ("Q4",), rep)

        after_prose = """\
Quality pass:
- Q1 Reuse: checked — ok.

Closing unindented note.

  #### Not inside Q1
- Q2 Tactics: checked — ok.
- Q3 Hypotheses: checked — ok.
- Q4 Proof structure: checked — ok.
- Q5 Public surface: checked — ok.
"""
        rep_prose = cqp.check_body(after_prose)
        self.assertEqual(rep_prose.missing_items, ("Q2", "Q3", "Q4", "Q5"), rep_prose)

    def test_header_q1_q5_suffix_variants_and_prose_rejection(self):
        items = "\n".join(CLEAN_BODY.splitlines()[3:]) + "\n"
        valid_headers = [
            "Quality pass: Q1–Q5",
            "## Quality pass: Q1–Q5",
            "### Quality pass: Q1–Q5",
            "Quality pass: Q1-Q5",
            "Quality pass: Q1—Q5",
            "**Quality pass:** Q1–Q5",
            "**Quality pass: Q1–Q5**",
            "## Quality pass — Q1–Q5",
            "## `Quality pass`: `Q1`–`Q5`",
            "Quality pass Q1-Q5",
            "Quality pass: Q1–Q5:",
        ]
        for header in valid_headers:
            with self.subTest(valid_header=header):
                rep = cqp.check_body(f"{header}\n{items}")
                self.assertFalse(rep.needs_notice, (header, rep))

        invalid_headers = [
            "Quality pass: Q1–Q5 checked — Q1: ok; Q2: ok.",
            "Quality pass: Q1–Q5 done.",
            "Quality passQ1-Q5",
            "This PR adds Quality pass: Q1–Q5",
            "Quality pass: all five items checked.",
            "Quality pass (Q1–Q5) completed.",
            "    Quality pass:",
            "\tQuality pass:",
        ]
        for header in invalid_headers:
            with self.subTest(invalid_header=header):
                rep = cqp.check_body(f"{header}\n{items}")
                self.assertTrue(rep.missing_block, (header, rep))

    def test_hard_wrapped_parenthetical_and_label_prompts(self):
        # Modeled directly on #11013 (Q2–Q5 wrapped inside `(...)`).
        clean_wrapped = """\
Quality pass:
- Q1 Reuse (Mathlib / CSLib / CslibFrontier defs, theorems, private siblings, open PRs): checked —
  reuses `Foo.bar`.
- Q2 Shipped tactics & combinators (check `CslibFrontier/Tactic/` and module docstrings for this
  area; explain any bypass): checked — uses `fun_prop`.
- Q3 Hypotheses, generality & boundary values (statement-level hypothesis check, generality, and
  junk-value boundaries per `policy/taste.md`): checked — guards tested.
- Q4 Proof structure, symmetry & length (`proof_lengths.py` `--base`; no `def := by`
  or avoidable `import all` `foo (`
  `bar`): checked — max 42 lines.
- Q5 Public surface, callers & faithfulness
  (callers & placement per `policy/taste.md`): checked — minimal exports.
"""
        rep = cqp.check_body(clean_wrapped)
        self.assertFalse(rep.needs_notice, rep)

        wrapped_bare_label_clean = (
            "Quality pass:\n"
            "- Q1 Reuse: checked — ok.\n"
            "- Q2 Tactics: checked — ok.\n"
            "- Q3 Hypotheses: checked — ok.\n"
            "- Q4 Proof structure, symmetry,\n"
            "  length & imports: checked — all under 50 lines.\n"
            "- Q5 Public surface: checked — ok.\n"
        )
        self.assertFalse(cqp.check_body(wrapped_bare_label_clean).needs_notice)

        bad_q2_cases = [
            "- Q2 Shipped tactics (check `CslibFrontier/Tactic/`\n  area; explain any bypass): …",
            "- Q2 Shipped tactics (check `CslibFrontier/Tactic/`\n  area; explain any bypass):\n  TODO",
            "- Q2 Shipped tactics (check `CslibFrontier/Tactic/`\n  area; explain any bypass) — TBD",
            "- Q2 Shipped tactics (check `CslibFrontier/Tactic/`\n  area; explain any bypass):",
            "- Q2 Shipped tactics &\n  combinators: …",
        ]
        for q2 in bad_q2_cases:
            with self.subTest(q2=q2):
                body = (
                    "Quality pass:\n"
                    "- Q1 Reuse: checked — ok.\n"
                    f"{q2}\n"
                    "- Q3 Hypotheses: checked — ok.\n"
                    "- Q4 Proof structure: checked — ok.\n"
                    "- Q5 Public surface: checked — ok.\n"
                )
                rep = cqp.check_body(body)
                self.assertEqual(rep.placeholder_items, ("Q2",), rep)
                buf = io.StringIO()
                with mock.patch.object(sys, "stdin", io.StringIO(body)), redirect_stdout(buf):
                    self.assertEqual(cqp.main(["--file", "-", "--strict"]), 1, q2)

        unclosed_prose = (
            "Quality pass:\n"
            "- Q1 reused `Foo` (see PR #123\n"
            "- Q2 Tactics: checked — ok.\n"
            "- Q3 Hypotheses: checked — ok.\n"
            "- Q4 Proof structure: checked — ok.\n"
            "- Q5 Public surface: checked — ok.\n"
        )
        rep_unclosed = cqp.check_body(unclosed_prose)
        self.assertFalse(rep_unclosed.has_findings, rep_unclosed)
        self.assertEqual(rep_unclosed.missing_status_items, ("Q1",), rep_unclosed)

    def test_punctuated_tag_before_label(self):
        bad_body = """\
Quality pass:
- Q1: Reuse: …
- **Q2:** Tactics: TODO
- Q3. Hypotheses: ...
- **Q4: Proof structure** — TODO
- Q5 - Public surface:
"""
        rep_bad = cqp.check_body(bad_body)
        self.assertEqual(rep_bad.placeholder_items, ("Q1", "Q2", "Q3", "Q4", "Q5"), rep_bad)
        buf = io.StringIO()
        with mock.patch.object(sys, "stdin", io.StringIO(bad_body)), redirect_stdout(buf):
            self.assertEqual(cqp.main(["--file", "-", "--strict"]), 1)

        more_bad_q1 = [
            "- `Q1:` Reuse: TODO",
            "- Q1 — Reuse (Mathlib): …",
            "- Q1: Reuse.",
            "- Q1: (Reuse) — TODO",
            "- Q1: Reuse (check\n  Mathlib): …",
            "- **Q1:** **Reuse:** TODO",
            "- Q1: Reuse — checked",
        ]
        tail = (
            "- Q2 Tactics: checked — ok.\n"
            "- Q3 Hypotheses: checked — ok.\n"
            "- Q4 Proof structure: checked — ok.\n"
            "- Q5 Public surface: checked — ok.\n"
        )
        for q1 in more_bad_q1:
            with self.subTest(bad_q1=q1):
                rep = cqp.check_body(f"Quality pass:\n{q1}\n{tail}")
                self.assertEqual(rep.placeholder_items, ("Q1",), (q1, rep))

        good_body = """\
Quality pass:
- **Q1:** Reuse: checked — ok.
- **Q2: Tactics** — checked — ok.
- Q3. Hypotheses: checked — ok.
- Q4: Proof structure. Checked — ok.
- Q5 - Public surface (check
  callers): n/a — internal.
"""
        self.assertFalse(cqp.check_body(good_body).needs_notice)

        prose_kept = """\
Quality pass:
- Q1: reused `Foo.bar`: see `Bar.lean`.
- Q2: (reused `wram_simp`)
- Q3: `Foo.baz` — boundary verified.
- Q4 Tactics: checked — ok.
- Q5 Public surface: checked — ok.
"""
        rep_prose = cqp.check_body(prose_kept)
        self.assertFalse(rep_prose.has_findings, rep_prose)
        self.assertEqual(rep_prose.missing_status_items, ("Q1", "Q2", "Q3"), rep_prose)

    def test_setext_h2_header_and_block_terminators(self):
        items = "\n".join(CLEAN_BODY.splitlines()[3:]) + "\n"
        for header in (
            "Quality pass\n------------",
            "Quality pass: Q1–Q5\n-------------------",
            "Quality pass\n--",
        ):
            with self.subTest(setext_header=header):
                rep = cqp.check_body(f"{header}\n{items}")
                self.assertFalse(rep.needs_notice, (header, rep))

        for header in ("Quality pass\n\n---", "## Quality pass\n---"):
            with self.subTest(hr_after_header=header):
                rep = cqp.check_body(f"{header}\n{items}")
                self.assertEqual(rep.missing_items, cqp.ITEMS, (header, rep))

        for sep in ("Validation\n--", "- - -", "* * *", "_ _ _"):
            with self.subTest(separator=sep):
                body = (
                    "Quality pass:\n"
                    "- Q1 Reuse: checked — ok.\n"
                    "- Q2 Tactics: checked — ok.\n"
                    "- Q3 Hypotheses: checked — ok.\n"
                    "- Q5 Public surface: checked — ok.\n\n"
                    f"{sep}\n"
                    "- Q4 mentioned later must not count.\n"
                )
                rep = cqp.check_body(body)
                self.assertEqual(rep.missing_items, ("Q4",), (sep, rep))

    def test_list_continuation_indent_uses_actual_marker_width(self):
        breaks_cases = [
            ("ordered_1", "1. Q1 Reuse: checked — ok.\n  ## Validation\n"),
            ("ordered_10", "10. Q1 Reuse: checked — ok.\n   ## Validation\n"),
            ("wide_dash", "-   Q1 Reuse: checked — ok.\n  ## Validation\n"),
            ("ordered_hr", "1. Q1 Reuse: checked — ok.\n  ---\n"),
            ("tab_bullet", "-\tQ1 Reuse: checked — ok.\n  ## Validation\n"),
        ]
        rest = (
            "2. Q2 Tactics: checked — ok.\n"
            "3. Q3 Hypotheses: checked — ok.\n"
            "4. Q4 Proof structure: checked — ok.\n"
            "5. Q5 Public surface: checked — ok.\n"
        )
        for label, head in breaks_cases:
            with self.subTest(breaks=label):
                rep = cqp.check_body(f"Quality pass:\n{head}{rest}")
                self.assertEqual(rep.missing_items, ("Q2", "Q3", "Q4", "Q5"), (label, rep))

        cont_cases = [
            ("ordered_3sp", "1. Q1 Reuse: checked — ok.\n   #### Details\n   Note.\n"),
            ("five_sp_code_rule", "-     Q1 Reuse: checked — ok.\n  #### Details\n  Note.\n"),
        ]
        for label, head in cont_cases:
            with self.subTest(continues=label):
                rep = cqp.check_body(f"Quality pass:\n{head}{rest}")
                self.assertFalse(rep.needs_notice, (label, rep))

    def test_indented_heading_item_precedes_continuation_and_deeper_subheadings(self):
        indented_q2 = """\
Quality pass:
- Q1 Reuse: checked — ok.
  ### Q2 Tactics
  checked — used `ring`.
- Q3 Hypotheses: checked — ok.
- Q4 Proof structure: checked — ok.
- Q5 Public surface: checked — ok.
"""
        self.assertFalse(cqp.check_body(indented_q2).needs_notice)

        deeper_sub = """\
Quality pass:
### Q1 Reuse
checked — reused `Foo`.

Second paragraph.

#### Details
Checked sibling files too.

### Q2 Tactics
checked — ok.
### Q3 Hypotheses
checked — ok.
### Q4 Proof structure
checked — ok.
### Q5 Public surface
checked — ok.
"""
        self.assertFalse(cqp.check_body(deeper_sub).needs_notice)

        peer_heading = """\
Quality pass:
### Q1 Reuse
checked — ok.
### Validation
### Q2 Tactics
checked — ok.
"""
        self.assertEqual(cqp.check_body(peer_heading).missing_items, ("Q2", "Q3", "Q4", "Q5"))

    def test_indented_code_blocks_and_nested_headers_do_not_hijack_or_end_block(self):
        for suffix in (
            "\n    Quality pass:\n",
            "\n\tQuality pass:\n",
            "\n## Notes\n- See section:\n  ### Quality pass\n",
            "\n## Notes\n- Loose item:\n\n  ### Quality pass\n",
        ):
            with self.subTest(suffix=suffix.strip()[:25]):
                rep = cqp.check_body(CLEAN_BODY + suffix)
                self.assertFalse(rep.needs_notice, (suffix, rep))

        nested_in_q1 = """\
Quality pass:
- Q1 Reuse: checked — ok.
  ### Quality pass
  Discussed template header.
- Q2 Tactics: checked — ok.
- Q3 Hypotheses: checked — ok.
- Q4 Proof structure: checked — ok.
- Q5 Public surface: checked — ok.
"""
        self.assertFalse(cqp.check_body(nested_in_q1).needs_notice)

        exits_ordered = (
            "1. Earlier note:\n"
            "  ### Quality pass\n"
            + "\n".join(CLEAN_BODY.splitlines()[3:])
            + "\n"
        )
        self.assertFalse(cqp.check_body(exits_ordered).needs_notice)

        code_in_heading_item = """\
Quality pass:
### Q1 Reuse
checked — verified script output:
    # comment
    ---
    ===
    Quality pass:

    # second indented code block

    ---

### Q2 Tactics
checked — ok.
### Q3 Hypotheses
checked — ok.
### Q4 Proof structure
checked — ok.
### Q5 Public surface
checked — ok.
"""
        self.assertFalse(cqp.check_body(code_in_heading_item).needs_notice)

        code_q2 = """\
Quality pass:
### Q1 Reuse
checked — example:
    ### Q2 Tactics
    checked — fake.
### Q3 Hypotheses
checked — ok.
### Q4 Proof structure
checked — ok.
### Q5 Public surface
checked — ok.
"""
        self.assertEqual(cqp.check_body(code_q2).missing_items, ("Q2",))

    def test_bare_informal_status_bang_and_joined_status_tags(self):
        bad_q1 = [
            "- Q1 Reuse: pass",
            "- Q1 Reuse: pass.",
            "- Q1 Reuse: pass!",
            "- Q1 Reuse: passed",
            "- Q1 Reuse: done",
            "- Q1 Reuse: done.",
            "- Q1 Reuse: skipped",
            "- Q1 Reuse: skipped.",
            "- Q1 Reuse: clean",
            "- Q1 Reuse: clean.",
            "- Q1 Reuse: cleaned",
            "- Q1 Reuse: ok",
            "- Q1 Reuse: ok.",
            "- Q1 Reuse: OK!",
            "- Q1 Reuse: checked!",
            "- Q1 Reuse: **checked!**",
            "- Q1 Reuse: n/a!",
            "- Q1 Reuse: changed?",
            "- Q1 Reuse: checked! TODO",
            "- Q1 Reuse: changed, checked — TODO",
            "- Q1 Reuse: changed & checked — TODO",
            "- Q1 Reuse: changed and checked — TODO",
            "- Q1 Reuse: changed, checked.",
            "- Q1 Reuse: pass, clean",
        ]
        tail = (
            "- Q2 Tactics: checked — ok.\n"
            "- Q3 Hypotheses: checked — ok.\n"
            "- Q4 Proof structure: checked — ok.\n"
            "- Q5 Public surface: checked — ok.\n"
        )
        for q1 in bad_q1:
            with self.subTest(bad_q1=q1):
                body = f"Quality pass:\n{q1}\n{tail}"
                rep = cqp.check_body(body)
                self.assertEqual(rep.placeholder_items, ("Q1",), (q1, rep))
                buf = io.StringIO()
                with mock.patch.object(sys, "stdin", io.StringIO(body)), redirect_stdout(buf):
                    self.assertEqual(cqp.main(["--file", "-", "--strict"]), 1, q1)

        self.assertTrue(cqp.has_status_tag("checked!"))
        self.assertTrue(cqp.is_placeholder("checked!"))

        for q1 in (
            "- Q1 Reuse: checked! Reused `Foo`.",
            "- Q1 Reuse: changed, checked — reused `Foo`.",
            "- Q1 Reuse: changed & checked — reused `Foo`.",
            "- Q1 Reuse: declined, not run.",
        ):
            with self.subTest(clean_q1=q1):
                self.assertFalse(cqp.check_body(f"Quality pass:\n{q1}\n{tail}").needs_notice)

        rep_ok_note = cqp.check_body(f"Quality pass:\n- Q1 Reuse: ok. Reused `Foo`.\n{tail}")
        self.assertFalse(rep_ok_note.has_findings, rep_ok_note)
        self.assertEqual(rep_ok_note.missing_status_items, ("Q1",), rep_ok_note)

    def test_inline_code_comment_delimiters_and_range_intro(self):
        code_comments = """\
Quality pass:
- Q1 Reuse: checked — escapes `<!--` and `` `<!--` `` cleanly.
- Q2 Tactics: checked — ok.
- Q3 Hypotheses: checked — ok.
- Q4 Proof structure: checked — pairs with `-->` in tests.
- Q5 Public surface: checked — ok.
"""
        self.assertFalse(cqp.check_body(code_comments).needs_notice)

        range_intro = """\
Quality pass:
Q1–Q5 for this PR:
- Q1 Reuse: …
- Q2 Tactics: checked — ok.
- Q3 Hypotheses: checked — ok.
- Q4 Proof structure: checked — ok.
- Q5 Public surface: checked — ok.
"""
        rep = cqp.check_body(range_intro)
        self.assertEqual(rep.placeholder_items, ("Q1",), rep)

    def test_atx_heading_items_keep_body_across_blank_lines_and_end_on_setext(self):
        spaced = """\
## Quality pass

### Q1 Reuse

checked — reused `Foo.bar`.

### Q2 Tactics

- checked — used `ring`.

### Q3

checked — boundary `0` verified.

### Q4: Proof structure

checked — short proof.

### Q5 Public surface

checked — minimal exports.

---
"""
        self.assertFalse(cqp.check_body(spaced).needs_notice)
        for setext_tail in (
            "\n\nValidation\n----------\n- Q4 mentioned later.\n",
            "\nValidation\n==========\n- Q4 mentioned later.\n",
        ):
            body = (
                "## Quality pass\n\n### Q1 Reuse\n\nchecked — ok.\n"
                "### Q2 Tactics\n\nchecked — ok.\n### Q3 Hypotheses\n\nchecked — ok.\n"
                f"### Q5 Public surface\n\nchecked — ok.{setext_tail}"
            )
            with self.subTest(tail=setext_tail.strip()[:20]):
                self.assertEqual(cqp.check_body(body).missing_items, ("Q4",))
        empty_before_setext = (
            "## Quality pass\n\n### Q1 Reuse\n\nValidation\n----------\n"
            "### Q2 Tactics\n\nchecked — ok.\n"
        )
        rep = cqp.check_body(empty_before_setext)
        self.assertEqual(rep.placeholder_items, ("Q1",), rep)
        self.assertEqual(rep.missing_items, ("Q2", "Q3", "Q4", "Q5"), rep)

    def test_unlabelled_prose_with_trailing_or_internal_status_word(self):
        tail = (
            "- Q2 Tactics: checked — ok.\n- Q3 Hypotheses: checked — ok.\n"
            "- Q4 Proof structure: checked — ok.\n- Q5 Public surface: checked — ok.\n"
        )
        prose_q1 = [
            "- Q1 searched Mathlib and CSLib — clean.",
            "- Q1 uses `wram_simp` — checked.",
            "- Q1 internal refactor only — n/a.",
            "- Q1 searched Mathlib: clean.",
            "- Q1 searched Mathlib and confirmed all imports are\n  clean.",
            "- Q1: (internal refactor only) — n/a.",
            "- Q1 (internal refactor only). n/a.",
            "- Q1 searched Mathlib: checked all sibling files.",
            "- Q1 `proof_length` — clean.",
        ]
        for q1 in prose_q1:
            with self.subTest(q1=q1):
                rep = cqp.check_body(f"Quality pass:\n{q1}\n{tail}")
                self.assertFalse(rep.has_findings, (q1, rep))
                self.assertEqual(rep.missing_status_items, ("Q1",), (q1, rep))
        extended_labels = (
            "Quality pass:\n- Q1 Reuse: checked — ok.\n- Q2 Tactics: checked — ok.\n"
            "- Q3 Hypotheses & boundary checks: checked — ok.\n"
            "- Q4 Proof structure: checked — ok.\n"
            "- Q5 Public surface & assumptions: checked — ok.\n"
        )
        self.assertFalse(cqp.check_body(extended_labels).needs_notice)

    def test_header_and_label_parsing_linear_time_60kb(self):
        payloads = [
            "quality pass" + "*" * 60_000 + "!",
            "quality pass:" + "*" * 60_000 + "!",
            "Quality pass:\n- Q1 foo" + " " * 60_000 + "bar",
            "Quality pass:\n- Q1 " + "`" * 60_000 + " foo",
            "Quality pass:\n- Q1 " + "Reuse\n" * 10_000 + "checked — ok.",
        ]
        for idx, payload in enumerate(payloads):
            with self.subTest(case=idx):
                t0 = time.perf_counter()
                cqp.check_body(payload)
                self.assertLess(time.perf_counter() - t0, 0.2)
        items = "\n".join(CLEAN_BODY.splitlines()[3:]) + "\n"
        self.assertTrue(cqp.check_body(f"Quality pass ()\n{items}").missing_block)
        self.assertFalse(cqp.check_body(f"Quality pass : Q1–Q5\n{items}").needs_notice)

    def test_continuation_labels_wrapped_bare_headers_and_range_intros(self):
        tail = (
            "- Q2 Tactics: checked — ok.\n- Q3 Hypotheses: checked — ok.\n"
            "- Q4 Proof structure: checked — ok.\n- Q5 Public surface: checked — ok.\n"
        )
        for bad_q1 in ("- Q1:\n  Reuse: …", "- Q1:\n  Reuse: TODO", "- Q1\n  Reuse: …",
                       "### Q1\n\nReuse: TODO"):
            with self.subTest(bad_q1=bad_q1):
                rep = cqp.check_body(f"Quality pass:\n{bad_q1}\n{tail}")
                self.assertEqual(rep.placeholder_items, ("Q1",), (bad_q1, rep))
        self.assertFalse(
            cqp.check_body(f"Quality pass:\n- Q1:\n  Reuse: checked — ok.\n{tail}").needs_notice
        )

        for suffix in (
            "\n## Validation\nRan checks and finished the\nquality pass\nbefore opening.\n",
            "\n## Validation\n- Ran checks and finished the\nquality pass\nbefore opening.\n",
            "\n## Validation\n\nquality pass\nwas completed before opening.\n",
        ):
            with self.subTest(suffix=suffix.strip()[:35]):
                self.assertFalse(cqp.check_body(CLEAN_BODY + suffix).needs_notice)
        lazy_in_q1 = (
            f"Quality pass:\n- Q1 Reuse: checked — ran the\nquality pass\nscript cleanly.\n{tail}"
        )
        self.assertFalse(cqp.check_body(lazy_in_q1).needs_notice)
        standalone_bare = f"Summary.\n\nQuality pass\n\n- Q1 Reuse: checked — ok.\n{tail}"
        self.assertFalse(cqp.check_body(standalone_bare).needs_notice)

        sub_ph = f"## Quality pass\n\n### Q1–Q5\n- Q1 Reuse: …\n{tail}"
        self.assertEqual(cqp.check_body(sub_ph).placeholder_items, ("Q1",))
        self.assertFalse(
            cqp.check_body(
                f"## Quality pass\n\n### Q1–Q5\n- Q1 Reuse: checked — ok.\n{tail}"
            ).needs_notice
        )
        self.assertEqual(
            cqp.check_body(f"Quality pass:\n- Q1–Q5:\n  - Q1 Reuse: …\n{tail}").placeholder_items,
            ("Q1",),
        )
        rep_grouped = cqp.check_body("Quality pass:\n- Q1 Reuse: …\n- Q2–Q5: see below.\n")
        self.assertEqual(rep_grouped.placeholder_items, ("Q1",), rep_grouped)
        self.assertEqual(rep_grouped.missing_items, ("Q2", "Q3", "Q4", "Q5"), rep_grouped)
        peer_range = (
            "## Quality pass\n- Q1 Reuse: checked — ok.\n- Q2 Tactics: checked — ok.\n"
            "- Q3 Hypotheses: checked — ok.\n- Q5 Public surface: checked — ok.\n"
            "## Q1–Q5 Appendix\n- Q4 mentioned later.\n"
        )
        self.assertEqual(cqp.check_body(peer_range).missing_items, ("Q4",))

    def test_status_boundary_excludes_intraword_underscore(self):
        self.assertFalse(cqp.has_status_tag("`checked_add` handles overflow."))
        self.assertFalse(cqp.is_placeholder("`checked_todo`"))
        self.assertFalse(cqp.has_status_tag("`checked_todo`"))
        self.assertTrue(cqp.has_status_tag("_checked_ — reused `Foo`."))
        self.assertTrue(cqp.has_status_tag("__checked__ — reused `Foo`."))
        self.assertTrue(cqp.is_placeholder("_checked_"))
        self.assertTrue(cqp.is_placeholder("__checked__"))
        tail = (
            "- Q2 Tactics: checked — ok.\n- Q3 Hypotheses: checked — ok.\n"
            "- Q4 Proof structure: checked — ok.\n- Q5 Public surface: checked — ok.\n"
        )
        rep = cqp.check_body(f"Quality pass:\n- Q1 Reuse: `checked_add` handles overflow.\n{tail}")
        self.assertFalse(rep.has_findings, rep)
        self.assertEqual(rep.missing_status_items, ("Q1",), rep)


class CliAndEventTests(unittest.TestCase):
    def _run_event(self, repo: Path, base: str, body: str, created_at: str,
                   extra: list[str] | None = None, summary: Path | None = None
                   ) -> tuple[int, str, str]:
        event_path = repo / ".event.json"
        event_path.write_text(
            json.dumps({"pull_request": {"body": body, "created_at": created_at}}),
            encoding="utf-8",
        )
        env = dict(os.environ)
        if summary is not None:
            env["GITHUB_STEP_SUMMARY"] = str(summary)
        else:
            env.pop("GITHUB_STEP_SUMMARY", None)
        buf = io.StringIO()
        argv = ["--event", str(event_path), "--base", base, "--root", str(repo), *(extra or [])]
        with mock.patch.dict(os.environ, env, clear=True), redirect_stdout(buf):
            code = cqp.main(argv)
        event_path.unlink()
        summary_text = summary.read_text(encoding="utf-8") if summary and summary.exists() else ""
        return code, buf.getvalue(), summary_text

    def test_pre_cutoff_library_pr_emits_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo(repo, {"CslibFrontier/A.lean": "def a := 1\n"})
            _commit_changes(repo, write={"CslibFrontier/A.lean": "def a := 2\n"})
            summary = repo / "summary.md"
            code, out, summ = self._run_event(
                repo, base, "No block.", PRE_CUTOFF, ["--github", "--strict"], summary
            )
            self.assertEqual(code, 0)
            self.assertEqual(out, "")
            self.assertEqual(summ, "")

    def test_non_library_pr_emits_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo(repo, {
                "CslibFrontier.lean": "import CslibFrontier.A\n",
                "CslibFrontier/A.lean": "def a := 1\n",
                "scripts/foo.py": "x = 1\n",
            })
            _commit_changes(repo, write={
                "CslibFrontier.lean": "import CslibFrontier.A\n-- note\n",
                "CslibFrontier/README.md": "docs\n",
                "CslibFrontierTests/T.lean": "def t := 1\n",
                "manual/guide.md": "hi\n",
                "scripts/foo.py": "x = 2\n",
            })
            summary = repo / "summary.md"
            code, out, summ = self._run_event(
                repo, base, "No block.", POST_CUTOFF, ["--github", "--strict"], summary
            )
            self.assertEqual(code, 0)
            self.assertEqual(out, "")
            self.assertEqual(summ, "")

    def test_deleted_library_file_counts_as_library_pr(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo(repo, {"CslibFrontier/Old.lean": "def old := 1\n"})
            _commit_changes(repo, delete=("CslibFrontier/Old.lean",))
            code, out, _ = self._run_event(repo, base, "Removed old file.", POST_CUTOFF, ["--strict"])
            self.assertEqual(code, 1)
            self.assertIn("### Quality pass notice (advisory)", out)

    def test_github_annotation_summary_caveat_and_strict_exit(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo(repo, {"README.md": "hi\n"})
            _commit_changes(repo, write={"CslibFrontier/New.lean": "def x := 1\n"})
            summary = repo / "summary.md"
            partial = (
                "Quality pass:\n"
                "- Q1: checked — ok.\n"
                "- Q2: checked — ok.\n"
                "- Q3: …\n"
                "- Q5: prose without tag.\n"
            )
            code, out, summ = self._run_event(
                repo, base, partial, POST_CUTOFF, ["--github"], summary
            )
            self.assertEqual(code, 0)
            self.assertIn("::notice title=Quality pass notice::", out)
            self.assertIn("missing Q4", out)
            self.assertIn("empty/placeholder Q3", out)
            self.assertIn("no leading template status tag on Q5", out)
            self.assertIn("### Quality pass notice (advisory)", summ)
            self.assertIn("pull_request.body", summ)
            self.assertIn("later `Quality pass:` comment by the PR author", summ)
            self.assertIn("`opened`, `synchronize`, and `reopened`", summ)

            code_strict, _, _ = self._run_event(repo, base, partial, POST_CUTOFF, ["--strict"])
            self.assertEqual(code_strict, 1)

            # Missing status tags alone stay exit 0 even under --strict.
            no_tags = (
                "Quality pass:\n"
                "- Q1: reused foo.\n- Q2: used simp.\n- Q3: verified n = 0.\n"
                "- Q4: short.\n- Q5: minimal.\n"
            )
            code_tags, _, _ = self._run_event(repo, base, no_tags, POST_CUTOFF, ["--strict"])
            self.assertEqual(code_tags, 0)

            # Clean PR writes no annotation and nothing to summary.
            clean_summary = repo / "clean_summary.md"
            code_clean, out_clean, summ_clean = self._run_event(
                repo, base, CLEAN_BODY, POST_CUTOFF, ["--github", "--strict"], clean_summary
            )
            self.assertEqual(code_clean, 0)
            self.assertNotIn("::notice", out_clean)
            self.assertEqual(summ_clean, "")

    def test_pr_flag_uses_gh_json(self):
        payload = json.dumps({
            "createdAt": POST_CUTOFF,
            "body": "No quality pass.",
            "files": [{"path": "CslibFrontier/Foo.lean"}],
        })
        completed = subprocess.CompletedProcess([], 0, stdout=payload, stderr="")
        buf = io.StringIO()
        with mock.patch.object(cqp.subprocess, "run", return_value=completed), redirect_stdout(buf):
            code = cqp.main(["--pr", "11020", "--strict"])
        self.assertEqual(code, 1)
        self.assertIn("No `Quality pass:`", buf.getvalue())

    def test_bad_base_skips_in_advisory_mode(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_repo(repo, {"README.md": "hi\n"})
            code, out, _ = self._run_event(repo, "nonexistent-ref", "No block.", POST_CUTOFF)
            self.assertEqual(code, 0)
            self.assertIn("skipped", out)

    def test_escape_workflow_command_chars(self):
        self.assertEqual(cqp.escape("100%\r\nok"), "100%25%0D%0Aok")


if __name__ == "__main__":
    unittest.main()
