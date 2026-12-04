# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `scripts/audit_packet.py` (pure Python, no Lean installation required)."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_packet as ap  # noqa: E402


class AuditPacketFixtureTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="cslib-audit-packet-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

        # Synthetic bibliography (one 2026 preprint, one classic textbook).
        (self.root / "references.bib").write_text(
            """@misc{Alice2026,
  author = {Alice Example},
  title = {Sharp Bounds on Widget Schemes},
  year = {2026},
  eprint = {2603.12345v2},
  archivePrefix = {arXiv},
  doi = {10.1000/widget.2026}
}

@book{Goldreich2007Draft,
  author = {Oded Goldreich},
  title = {Computational Complexity},
  year = {2007},
  url = {https://example.invalid/goldreich}
}
""",
            encoding="utf-8",
        )

        # `manual/sources.md` provenance note.
        (self.root / "manual/programs-crypto-and-probability").mkdir(parents=True)
        (self.root / "manual/sources.md").write_text(
            """# Primary sources

<a id="alice2026"></a>
## alice2026

Alice Example. *Sharp Bounds on Widget Schemes*, arXiv:2603.12345v2, 2026.
Checked against the arXiv v2 PDF (SHA-256 `0123456789abcdef0123456789abcdef`): Theorem 4.2 on p. 11.
""",
            encoding="utf-8",
        )

        # Assumptions inventory with one novel and one unverified-locator assumption.
        (self.root / "CslibFrontierTests/Crypto").mkdir(parents=True)
        (self.root / "CslibFrontierTests/Crypto/WidgetTest.lean").write_text(
            """import CslibFrontier.Crypto.Widget

theorem not_widgetHard_trivial : ¬ Cslib.Crypto.WidgetHard 0 := by trivial
theorem check_widget_secure : True := by
  have _ := @Cslib.Crypto.widget_secure
  trivial
""",
            encoding="utf-8",
        )
        (self.root / "manual/programs-crypto-and-probability/assumptions.md").write_text(
            """# Assumptions inventory

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `WidgetHard` | standard | [Alice2026] Definition 3.1 (locator not verified) | Uniform strict PPT adversaries. | [WidgetTest.lean](../../CslibFrontierTests/Crypto/WidgetTest.lean) `not_widgetHard_trivial` |
""",
            encoding="utf-8",
        )

        # Textbook audit table.
        (self.root / "results").mkdir()
        (self.root / "results/goldreich-2007.md").write_text(
            """| Item | Draft | Status |
|---|---|---|
| 4.2, Widget theorem | p. 11 | **Covered.** Proved by `Cslib.Crypto.widget_secure` on `WidgetInput`. |
""",
            encoding="utf-8",
        )

        # Baselines.
        (self.root / "scripts").mkdir()
        (self.root / "scripts/security_premises_baseline.json").write_text(
            json.dumps(
                {
                    "Cslib.Crypto.widget_secure": {
                        "module": "CslibFrontier/Crypto/Widget.lean",
                        "premises": ["hAux"],
                    }
                }
            ),
            encoding="utf-8",
        )
        (self.root / "scripts/reduction_witnesses_baseline.json").write_text(
            json.dumps(
                {
                    "Cslib.Crypto.widgetReduction": {
                        "module": "CslibFrontier/Crypto/Widget.lean",
                        "kind": "gap",
                    }
                }
            ),
            encoding="utf-8",
        )
        (self.root / "scripts/projection_chains_baseline.json").write_text(
            json.dumps({"CslibFrontier/Crypto/Widget.lean": 2}),
            encoding="utf-8",
        )
        (self.root / "scripts/hardness_assumptions_baseline.json").write_text(
            json.dumps({"docstrings": {}, "locators": {}, "headlines": {}}),
            encoding="utf-8",
        )

        # Library modules: base model (depth 2) -> scheme/assumption (depth 1) -> theorem (depth 0)
        # plus a downstream importer to exercise reach computation.
        (self.root / "CslibFrontier/Crypto").mkdir(parents=True)
        (self.root / "CslibFrontier/Crypto/Base.lean").write_text(
            """namespace Cslib.Crypto

/-- Underlying parameter record at depth 2. -/
structure WidgetSeed where
  bits : List Bool

/-- Canonical framing of `WidgetSeed`. -/
enc_structure encWidgetSeed : WidgetSeed where
  bits : encBits

end Cslib.Crypto
""",
            encoding="utf-8",
        )
        (self.root / "CslibFrontier/Crypto/Widget.lean").write_text(
            """public import CslibFrontier.Crypto.Base

namespace Cslib.Crypto

variable (κ : ℕ)

/-- Input record for the widget experiment. -/
structure WidgetInput where
  seed : WidgetSeed
  tag : Bool

/-- Hardness of breaking a widget family. -/
def WidgetHard (n : ℕ) : Prop := n > 0

/-- Admitted adversary predicate. -/
def WidgetAdversary (A : WidgetInput → Bool) : Prop := ∀ x, A x = A x

/-- **Widget security** ([Alice2026, Theorem 4.2]). -/
theorem widget_secure (A : WidgetInput → Bool) (hHard : WidgetHard κ) :
    WidgetAdversary A → ∃ x : WidgetInput, A x = A x := by
  intro _
  exact ⟨⟨⟨[]⟩, false⟩, rfl⟩

end Cslib.Crypto
""",
            encoding="utf-8",
        )
        (self.root / "CslibFrontier/Crypto/Client.lean").write_text(
            """import CslibFrontier.Crypto.Widget

namespace Cslib.Crypto

/-- Downstream corollary in a separate module. -/
theorem widget_client_cor : Cslib.Crypto.WidgetHard 1 := by decide

end Cslib.Crypto
""",
            encoding="utf-8",
        )

        # Registry entries (one high-risk cited result, one original result).
        (self.root / "CslibFrontierResults/Entries").mkdir(parents=True)
        (self.root / "CslibFrontierResults/Entries/Widget.lean").write_text(
            """import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Widget
import CslibFrontier.Crypto.Client

register_result "widget-security" where
  title := "Widget scheme security under WidgetHard"
  topic := "cryptography"
  sources := [
    { paper := Alice2026, theorem := "Theorem 4.2", locator := unverified }
  ]
  theorems := [Cslib.Crypto.widget_secure]
  corollaries := [Cslib.Crypto.widget_client_cor]
  scope := "Uniform adversaries on WidgetInput. Outside-fleet source check: https://example.invalid/pr/7#pullrequestreview-9."

register_result "widget-original-note" where
  title := "Positive parameter witness for WidgetHard"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [Cslib.Crypto.widget_client_cor]
  scope := "Original concrete non-vacuity observation."
""",
            encoding="utf-8",
        )

    def test_full_packet_extracts_sources_statement_recursive_defs_and_risk_flags(self):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = ap.main(["--id", "widget-security", "--depth", "2", "--from-source", "--json"], root=self.root)
        self.assertEqual(rc, 0)
        pkt = json.loads(buf.getvalue())

        # 1. Header & honest review status (outside-fleet agent check != human review).
        self.assertEqual(pkt["id"], "widget-security")
        self.assertEqual(pkt["area"], "cryptography")
        self.assertEqual(pkt["review"]["status"], "external_agent_reviewed")
        self.assertEqual(pkt["review"]["human_reviews"], 0)
        self.assertFalse(pkt["review"]["human_verified"])
        self.assertIn("0/1 human-reviewed", pkt["review"]["label"])
        self.assertEqual(pkt["location"]["registry_file"], "CslibFrontierResults/Entries/Widget.lean")
        self.assertEqual(pkt["location"]["registry_line"], 5)
        self.assertEqual(pkt["location"]["downstream_reach"], 1)

        # 2. Source claim: BibTeX + DOI/arXiv + SHA-256 note + textbook audit row.
        self.assertEqual(len(pkt["sources"]), 1)
        src = pkt["sources"][0]
        self.assertEqual(src["bib_key"], "Alice2026")
        self.assertEqual(src["source_theorem"], "Theorem 4.2")
        self.assertIsNone(src["locator"])
        self.assertTrue(src["frontier_preprint"])
        self.assertEqual(src["links"]["doi"], "https://doi.org/10.1000/widget.2026")
        self.assertEqual(src["links"]["arxiv"], "https://arxiv.org/abs/2603.12345v2")
        self.assertIsNotNone(src["sources_md"])
        self.assertIn("SHA-256", src["edition_note"])
        self.assertEqual(len(pkt["textbook_audits"]), 1)
        self.assertEqual(pkt["textbook_audits"][0]["item"], "4.2, Widget theorem")

        # 3. Lean statement, active section variable `κ`, hypotheses, and conclusion.
        thm = pkt["theorems"][0]
        self.assertEqual(thm["name"], "Cslib.Crypto.widget_secure")
        self.assertIn("Theorem 4.2", thm["docstring"])
        self.assertEqual(thm["active_section_variables"], ["(κ : ℕ)"])
        hyp_binders = [h["binder"] for h in thm["hypotheses"]]
        self.assertIn("(κ : ℕ)", hyp_binders)
        self.assertIn("(hHard : WidgetHard κ)", hyp_binders)
        self.assertIn("WidgetAdversary A", hyp_binders)
        self.assertIn("∃ x : WidgetInput", thm["conclusion"])

        # 4. Recursive opened definitions: depth 1 (`WidgetInput`, `WidgetHard`, `WidgetAdversary`)
        # and depth 2 (`WidgetSeed` from imported `Base.lean`).
        opened_by_name = {d["name"]: d["depth"] for d in pkt["opened_definitions"]}
        self.assertEqual(opened_by_name["Cslib.Crypto.WidgetInput"], 1)
        self.assertEqual(opened_by_name["Cslib.Crypto.WidgetHard"], 1)
        self.assertEqual(opened_by_name["Cslib.Crypto.WidgetAdversary"], 1)
        self.assertEqual(opened_by_name["Cslib.Crypto.WidgetSeed"], 2)

        # Depth 1 omits depth-2 definitions.
        buf_d1 = io.StringIO()
        with contextlib.redirect_stdout(buf_d1):
            ap.main(["--id", "widget-security", "--depth", "1", "--from-source", "--json"], root=self.root)
        names_d1 = {d["name"] for d in json.loads(buf_d1.getvalue())["opened_definitions"]}
        self.assertIn("Cslib.Crypto.WidgetInput", names_d1)
        self.assertNotIn("Cslib.Crypto.WidgetSeed", names_d1)

        # 5. Assurance: assumption match, security-premise hit, reduction gap, projection chain, test witness.
        assure = pkt["assurance"]
        self.assertEqual([a["name"] for a in assure["assumptions"]], ["Cslib.Crypto.WidgetHard"])
        codes = {f["code"] for f in assure["risk_flags"]}
        self.assertTrue(
            {
                "no_human_review",
                "unverified_assumption_locator",
                "security_premise_baseline",
                "reduction_witness_gap",
                "unverified_locator",
                "frontier_preprint",
                "projection_chains",
            }.issubset(codes),
            codes,
        )
        self.assertEqual(
            assure["test_witnesses"][0]["file"], "CslibFrontierTests/Crypto/WidgetTest.lean"
        )

        # 6. Markdown rendering includes checklist and six-point questions.
        md_buf = io.StringIO()
        with contextlib.redirect_stdout(md_buf):
            ap.main(["--theorem", "widget_secure", "--from-source"], root=self.root)
        md = md_buf.getvalue()
        self.assertIn("## 1. Source Claim & Provenance", md)
        self.assertIn("## 2. Lean Statement & Hypothesis Classification", md)
        self.assertIn("## 3. Opened Library Definitions", md)
        self.assertIn("## 4. Assurance, Assumptions & Risk Flags", md)
        self.assertIn("## 5. Verification Checklist", md)
        self.assertIn("Six-point mathematical check", md)
        self.assertIn("0/1 human-reviewed", md)

    def test_module_lookup_original_packet_and_priority_queue(self):
        # Module lookup works with relative path or dotted module name.
        mod_buf = io.StringIO()
        with contextlib.redirect_stdout(mod_buf):
            rc = ap.main(
                ["--module", "CslibFrontier/Crypto/Widget.lean", "--from-source", "--json"],
                root=self.root,
            )
        self.assertEqual(rc, 0)
        self.assertEqual(len(json.loads(mod_buf.getvalue())["packets"]), 1)

        # Original result packet renders clean provenance notice.
        orig_buf = io.StringIO()
        with contextlib.redirect_stdout(orig_buf):
            ap.main(["--id", "widget-original-note", "--from-source"], root=self.root)
        self.assertIn("Original library result", orig_buf.getvalue())

        # Priority queue ranks the high-risk, downstream-imported 2026 result #1.
        q_buf = io.StringIO()
        with contextlib.redirect_stdout(q_buf):
            rc = ap.main(["--queue", "--top", "5", "--from-source", "--json"], root=self.root)
        self.assertEqual(rc, 0)
        q_data = json.loads(q_buf.getvalue())
        self.assertEqual(q_data["human_reviewed"], 0)
        self.assertEqual(q_data["queue"][0]["id"], "widget-security")
        self.assertGreater(
            q_data["queue"][0]["priority_score"], q_data["queue"][1]["priority_score"]
        )

    def test_error_handling_for_unknown_selectors(self):
        err = io.StringIO()
        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as cm:
            ap.main(["--id", "nonexistent-slug", "--from-source"], root=self.root)
        self.assertEqual(cm.exception.code, 1)
        self.assertIn("Unknown result id", err.getvalue())

    def test_arrow_splitter_respects_binders_iff_morphism_arrows_and_big_operators(self):
        unsplit_cases = [
            "¬ ∃ L : (E ⊗[ℂ] E) ⊗[ℂ] A →ₗ[ℂ] (E ⊗[ℂ] E) ⊗[ℂ] A, ∀ ψ : E, ‖ψ‖ = 1 → ∃ aψ : A, P L ψ aψ",
            "∃ g : List Bool → List Bool, Computable g ∧ ∀ x, g x = x",
            "∃! x : ℕ → ℕ, P x → Q x",
            "∃ᶠ n in Filter.atTop, P n → Q n",
            "∀ᶠ n in Filter.atTop, P n → Q n",
            "P ↔ Q → R",
            "A → B ↔ C",
            "A <-> B -> C",
            "f = fun x : ℕ → ℕ => x",
            "let g : ℕ → ℕ := id; P g → Q g",
            "have h : P → Q := h0; R h",
            "∑' h : Fin n → α, w h ≤ 1",
            "𝔼 x : ι → Bool, f x = 0",
        ]
        for expr in unsplit_cases:
            with self.subTest(expr=expr):
                self.assertEqual(ap._split_top_level_arrows(expr), [expr])

        # Morphism arrows in a genuine premise stay intact while the outer `→` splits cleanly.
        for morph in ("→ₗ[ℂ]", "→ₛₗ[σ]", "→ₗᵢ[ℂ]", "→+*", "→*", "→+", "→ₐ[K]", "→L[ℝ]", "→₀"):
            expr = f"Nonempty (A {morph} B) → P → Q"
            with self.subTest(morph=morph):
                self.assertEqual(
                    ap._split_top_level_arrows(expr),
                    [f"Nonempty (A {morph} B)", "P", "Q"],
                )

        # Genuine premise before a right-extending conclusion or parenthesized iff still splits.
        self.assertEqual(
            ap._split_top_level_arrows("0 < ε → ∃ f : A →ₗ[ℝ] B, P f ↔ Q f"),
            ["0 < ε", "∃ f : A →ₗ[ℝ] B, P f ↔ Q f"],
        )
        self.assertEqual(
            ap._split_top_level_arrows("H → (P ↔ Q)"),
            ["H", "(P ↔ Q)"],
        )

    def test_section_variables_capture_dot_calls_transitive_types_and_respect_omit(self):
        (self.root / "CslibFrontier/Social.lean").write_text(
            """namespace Cslib.Social

variable {A : Type*}
variable {V : Type*} (F : Rule V A)
variable {F}

theorem dictatorial [Finite V] (hP : F.IsPareto) : F.IsDict := by trivial

section Metric
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [UnusedClass V]

omit [DecidableEq ι] in
/-- Docstring between `omit ... in` and declaration. -/
theorem embed (p : Fin n → Space ι) : ∃ f : Space ι →ₗ[ℝ] Space (Fin k), True := by trivial
end Metric

end Cslib.Social
""",
            encoding="utf-8",
        )
        pm = ap.parse_lean_module("CslibFrontier.Social", self.root)
        self.assertIsNotNone(pm)
        d1 = pm.by_full["Cslib.Social.dictatorial"]
        _, _, vars1 = ap.extract_hypotheses(d1)
        # Captures dot-applied `(F : Rule V A)` and transitive `{A : Type*}`, `{V : Type*}`,
        # ignoring bare `variable {F}` restatement.
        self.assertEqual(vars1, ["{A : Type*}", "{V : Type*}", "(F : Rule V A)"])

        d2 = pm.by_full["Cslib.Social.embed"]
        hyps2, conc2, vars2 = ap.extract_hypotheses(d2)
        # Keeps `{ι : Type*}` and `[Fintype ι]`, drops omitted `[DecidableEq ι]` and unrelated `[UnusedClass V]`.
        self.assertEqual(vars2, ["{ι : Type*}", "[Fintype ι]"])
        self.assertTrue(all(h["kind"] != "arrow_premise" for h in hyps2))
        self.assertEqual(conc2, "∃ f : Space ι →ₗ[ℝ] Space (Fin k), True")

    def test_ambiguous_assumption_stems_and_masked_matching(self):
        (self.root / "manual/programs-crypto-and-probability/assumptions.md").write_text(
            """# Assumptions inventory

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `Protocols.ROMSignature.EUFCMA` | standard | [Alice2026] Def 1 | — | — |
| `MACScheme.EUFCMA` | standard | [Alice2026] Def 2 | — | — |
| `SignatureScheme.EUFCMA` | standard | [Alice2026] Def 3 | — | — |
| `PrimeOrderGroupFamily.DDH` | standard | [Alice2026] Def 4 | — | — |
| `CyclicGroupFamily.DDH` | standard | [Alice2026] Def 5 | — | — |
| `SecretNovel` | novel | — | Novel test assumption. | — |
""",
            encoding="utf-8",
        )
        (self.root / "CslibFrontier/Crypto/Sig.lean").write_text(
            """namespace Cslib.Crypto
/-- Comment mentions MACScheme.EUFCMA and SecretNovel, which are NOT used in code! -/
theorem sig_euf (F : PrimeOrderGroupFamily) (h : F.DDH setup) :
    ROMSignature.EUFCMA enc scheme := by trivial
end Cslib.Crypto
""",
            encoding="utf-8",
        )
        ctx = ap.AssuranceContext(self.root)
        self.assertIn("EUFCMA", ctx.ambiguous_stems)
        self.assertIn("DDH", ctx.ambiguous_stems)
        code = (self.root / "CslibFrontier/Crypto/Sig.lean").read_text(encoding="utf-8")
        matched = [a["name"] for a in ctx.match_assumptions("CslibFrontier.Crypto.Sig", code, set())]
        self.assertEqual(
            matched,
            [
                "Cslib.Crypto.Protocols.ROMSignature.EUFCMA",
                "Cslib.Crypto.PrimeOrderGroupFamily.DDH",
            ],
        )
        # Queue ranker also uses masked token matching: does NOT flag `SecretNovel` from comment.
        q = ap.rank_audit_queue(
            [
                {
                    "id": "sig-euf",
                    "title": "Sig",
                    "area": "cryptography",
                    "canonical_topic": "cryptography",
                    "topic": "cryptography",
                    "module": "CslibFrontier.Crypto.Sig",
                    "theorems": ["Cslib.Crypto.sig_euf"],
                    "sources": [{"bib_key": "Alice2026", "source_theorem": "T1", "locator": "p.1"}],
                    "review_status": "recorded",
                    "locators_verified": True,
                }
            ],
            ctx,
            top=5,
        )
        self.assertFalse(any("novel" in r for r in q[0]["reasons"]), q[0]["reasons"])

    def test_url_source_lookup_preprint_years_multi_import_resolution_and_open_names(self):
        # Add URL-matched source entry, 2025 paper, and undated entry with 2026 access note.
        with (self.root / "references.bib").open("a", encoding="utf-8") as fh:
            fh.write(
                """
@misc{BonehShoup2023,
  author = {Dan Boneh and Victor Shoup},
  title = {Applied Cryptography},
  year = {2023},
  url = {https://crypto.example.org/book_0_6.pdf}
}
@misc{Sergeev2025Depth,
  author = {I. S. Sergeev},
  title = {Prefix depth},
  year = {2025},
  eprint = {2501.00001},
  archivePrefix = {arXiv}
}
@misc{UndatedClassic,
  author = {C. Classic},
  title = {Old notes},
  note = {Accessed 2026-11-01}
}
"""
            )
        with (self.root / "manual/sources.md").open("a", encoding="utf-8") as fh:
            fh.write(
                """
<a id="bs23"></a>
## bs23

Dan Boneh and Victor Shoup. https://crypto.example.org/book_0_6.pdf . Checked Theorem 15.1.
"""
            )
        ctx = ap.AssuranceContext(self.root)
        sn = ctx.sources.lookup("BonehShoup2023", ctx.bib["BonehShoup2023"])
        self.assertIsNotNone(sn)
        self.assertEqual(sn.heading, "bs23")
        self.assertEqual(ctx.bib["Sergeev2025Depth"].year, 2025)
        self.assertFalse(ctx.bib["Sergeev2025Depth"].is_frontier_preprint())
        self.assertIsNone(ctx.bib["UndatedClassic"].year)
        self.assertFalse(ctx.bib["UndatedClassic"].is_frontier_preprint())

        # Multi-import resolution maps each entry to its true owner and leaves missing empty
        # (never falling back to `candidate_modules[0]`).
        cands = ["CslibFrontier.Crypto.Base", "CslibFrontier.Crypto.Client", "CslibFrontier.Crypto.Widget"]
        self.assertEqual(
            ctx.resolve_entry_module(
                {"module": "", "candidate_modules": cands, "theorems": ["Crypto.widget_client_cor"]}
            ),
            "CslibFrontier.Crypto.Client",
        )
        self.assertEqual(
            ctx.resolve_entry_module(
                {"module": "", "candidate_modules": cands, "theorems": ["Nonexistent.thm"]}
            ),
            "",
        )
        # Dotted short name under `open Cslib in` resolves to full `Cslib.Crypto.widget_client_cor`.
        pkt = ap.build_packet(
            {
                "id": "open-short",
                "title": "Short dotted name",
                "area": "cryptography",
                "canonical_topic": "cryptography",
                "topic": "cryptography",
                "module": "",
                "candidate_modules": cands,
                "theorems": ["Crypto.widget_client_cor"],
                "corollaries": [],
                "sources": [],
                "original": True,
                "source_review": "recorded",
                "review_status": "recorded",
                "review_note": "",
                "registry_file": None,
                "registry_line": None,
                "scope": "Test.",
                "locators_verified": True,
            },
            ctx,
            {},
            depth=1,
            registry_mode="source_fallback",
        )
        self.assertEqual(pkt["theorems"][0]["name"], "Cslib.Crypto.widget_client_cor")
        self.assertEqual(pkt["location"]["module"], "CslibFrontier.Crypto.Client")

    def test_normalize_lean_meaning_strips_comments_docstrings_whitespace_and_preserves_tokens(self):
        raw = """/-! Module header doc -/
/-- Declaration docstring
    with /- nested block comment -/ inside -/
theorem   foo  (x' : ℕ)  -- trailing line comment
    /- outer /- inner -/ still outer -/
    (s : String := "keep  -- not a comment /- also not -/")
    (r : String := r#"raw -- kept"#)
    (c : Char := '"') :
    x'  +  1  >  0"""
        expected = (
            'theorem foo (x\' : ℕ) (s : String := "keep  -- not a comment /- also not -/") '
            '(r : String := r#"raw -- kept"#) (c : Char := \'"\') : x\' + 1 > 0'
        )
        self.assertEqual(ap.normalize_lean_meaning(raw), expected)
        # Adjacent tokens separated by a comment do not fuse.
        self.assertEqual(ap.normalize_lean_meaning("foo/- c -/bar"), "foo bar")
        self.assertEqual(ap.normalize_lean_meaning("foo-- c\nbar"), "foo bar")
        # Semantic token changes are preserved.
        self.assertNotEqual(
            ap.normalize_lean_meaning("def WidgetHard (n : ℕ) : Prop := n > 0"),
            ap.normalize_lean_meaning("def WidgetHard (n : ℕ) : Prop := n > 1"),
        )

    def test_compute_meaning_hash_pure_stability_and_sensitivity(self):
        sig_v1 = """/-- Old doc -/
theorem demo (n : ℕ) :
    let m := n + 1
    m > 0 := by
  omega"""
        sig_v2 = """/-- Completely rewritten docstring with [SomeCitation2026] -/
theorem   demo   (n : ℕ)  -- inline note
  : let m := n + 1
    m > 0 := by
  -- completely different proof body
  simpa using Nat.succ_pos n"""
        sig_where_v1 = "theorem demo2 : MyProp where\n  witness := 0"
        sig_where_v2 = "theorem demo2 : MyProp where\n  witness := 42  -- different proof witness"
        defs_a = [
            ("Cslib.Demo.A", "def A (x : ℕ) := x + 1  -- comment"),
            ("Cslib.Demo.B", "/-- doc -/\nstructure B where\n  /-- field doc -/\n  k : ℕ"),
        ]
        defs_b = [
            ("Cslib.Demo.B", "structure  B  where\n  k : ℕ  /- reworded -/"),
            ("Cslib.Demo.A", "def A (x : ℕ) :=\n  x + 1"),
        ]

        h1 = ap.compute_meaning_hash(sig_v1, ["(κ : ℕ)"], defs_a)
        h2 = ap.compute_meaning_hash(sig_v2, ["  (κ : ℕ)  -- sec comment"], defs_b)
        self.assertEqual(h1["meaning_hash"], h2["meaning_hash"])
        self.assertEqual(h1["sig_hash"], h2["sig_hash"])
        self.assertEqual(h1["deps"], h2["deps"])
        self.assertEqual(len(h1["meaning_hash"]), 64)
        self.assertEqual(h1["short_hash"], h1["meaning_hash"][:16])
        self.assertEqual(len(h1["sig_hash"]), 16)
        self.assertEqual(list(h1["deps"].keys()), ["Cslib.Demo.A", "Cslib.Demo.B"])

        # Proof after `where` is excluded.
        self.assertEqual(
            ap.compute_meaning_hash(sig_where_v1, [], {})["meaning_hash"],
            ap.compute_meaning_hash(sig_where_v2, [], {})["meaning_hash"],
        )

        # Changing `let m := n + 1` inside the statement (before proof `:=`) invalidates the hash.
        sig_let_changed = sig_v1.replace("let m := n + 1", "let m := n + 2")
        h_let = ap.compute_meaning_hash(sig_let_changed, ["(κ : ℕ)"], defs_a)
        self.assertNotEqual(h_let["meaning_hash"], h1["meaning_hash"])
        self.assertNotEqual(h_let["sig_hash"], h1["sig_hash"])

        # Changing active section variable invalidates sig_hash and meaning_hash.
        h_var = ap.compute_meaning_hash(sig_v1, ["(κ : ℤ)"], defs_a)
        self.assertNotEqual(h_var["meaning_hash"], h1["meaning_hash"])
        self.assertNotEqual(h_var["sig_hash"], h1["sig_hash"])

        # Changing one opened def changes meaning_hash and only that dep's hash.
        defs_mut = dict(defs_a)
        defs_mut["Cslib.Demo.A"] = "def A (x : ℕ) := x + 2"
        h_dep = ap.compute_meaning_hash(sig_v1, ["(κ : ℕ)"], defs_mut)
        self.assertNotEqual(h_dep["meaning_hash"], h1["meaning_hash"])
        self.assertEqual(h_dep["sig_hash"], h1["sig_hash"])
        self.assertNotEqual(h_dep["deps"]["Cslib.Demo.A"], h1["deps"]["Cslib.Demo.A"])
        self.assertEqual(h_dep["deps"]["Cslib.Demo.B"], h1["deps"]["Cslib.Demo.B"])

    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = ap.main(argv, root=self.root)
        return rc, buf.getvalue()

    def test_meaning_hash_staleness_lifecycle_and_exact_dependency_reporting(self):
        # 1. Before baseline exists: packet header shows `unrecorded`; `--check-stale` reports unrecorded.
        rc, md_unrec = self._run_cli(["--id", "widget-security", "--from-source"])
        self.assertEqual(rc, 0)
        self.assertIn("- **Meaning hash:** `", md_unrec)
        self.assertIn("(unrecorded)", md_unrec)

        rc, raw_unrec = self._run_cli(["--check-stale", "--fail-on-stale", "--json"])
        self.assertEqual(rc, 0)  # no stale entries, only unrecorded
        rep0 = json.loads(raw_unrec)
        self.assertFalse(rep0["hashes_file_exists"])
        self.assertEqual(rep0["stale"], [])
        self.assertEqual(
            [u["id"] for u in rep0["unrecorded"]], ["widget-original-note", "widget-security"]
        )

        # 2. Generate baseline snapshot with `--update-hashes`.
        rc, upd_out = self._run_cli(["--update-hashes"])
        self.assertEqual(rc, 0)
        self.assertIn("Wrote 2 meaning hashes", upd_out)
        hashes_path = self.root / "results/meaning_hashes.json"
        self.assertTrue(hashes_path.is_file())
        snapshot = json.loads(hashes_path.read_text(encoding="utf-8"))
        self.assertEqual(snapshot["schema_version"], 1)
        self.assertEqual(snapshot["depth"], 2)
        self.assertEqual(list(snapshot["entries"].keys()), ["widget-original-note", "widget-security"])
        ws_snap = snapshot["entries"]["widget-security"]
        self.assertEqual(ws_snap["theorem"], "Cslib.Crypto.widget_secure")
        self.assertEqual(ws_snap["module"], "CslibFrontier.Crypto.Widget")
        self.assertEqual(len(ws_snap["meaning_hash"]), 64)
        self.assertEqual(len(ws_snap["sig_hash"]), 16)
        self.assertIn("Cslib.Crypto.WidgetSeed", ws_snap["deps"])

        # Fresh check passes with 0 stale / 0 unrecorded / 0 removed.
        rc, raw_fresh = self._run_cli(["--check-stale", "--fail-on-stale", "--json"])
        self.assertEqual(rc, 0)
        rep_fresh = json.loads(raw_fresh)
        self.assertEqual(rep_fresh["fresh"], 2)
        self.assertEqual(rep_fresh["stale"], [])
        self.assertEqual(rep_fresh["unrecorded"], [])
        self.assertEqual(rep_fresh["removed"], [])

        # Packet header shows `fresh` at depth 2 and flags depth mismatch at depth 1.
        rc, md_fresh = self._run_cli(["--id", "widget-security", "--from-source"])
        self.assertEqual(rc, 0)
        self.assertIn(f"- **Meaning hash:** `{ws_snap['meaning_hash'][:16]}` (fresh)", md_fresh)

        rc, raw_d1 = self._run_cli(["--id", "widget-security", "--depth", "1", "--from-source", "--json"])
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(raw_d1)["meaning_hash"]["status"], "depth_mismatch")

        # 3. Proof-body, docstring, comment, and whitespace edits keep hash IDENTICAL.
        widget_path = self.root / "CslibFrontier/Crypto/Widget.lean"
        base_path = self.root / "CslibFrontier/Crypto/Base.lean"
        orig_widget = widget_path.read_text(encoding="utf-8")
        orig_base = base_path.read_text(encoding="utf-8")

        widget_path.write_text(
            orig_widget.replace(
                "/-- **Widget security** ([Alice2026, Theorem 4.2]). -/",
                "/-- Rewritten docstring with /- nested comment -/ and details. -/",
            ).replace(
                "  intro _\n  exact ⟨⟨⟨[]⟩, false⟩, rfl⟩",
                "  -- refactored proof body\n  intro hAdv\n  have _ := hAdv\n  refine ⟨⟨⟨[]⟩, false⟩, ?_⟩\n  rfl",
            ).replace(
                "/-- Hardness of breaking a widget family. -/",
                "/-- Clarified hardness docstring. -/",
            ),
            encoding="utf-8",
        )
        base_path.write_text(
            orig_base.replace(
                "  bits : List Bool",
                "  /-- Field docstring edit should not invalidate hash. -/\n  bits   :   List Bool  -- trailing",
            ),
            encoding="utf-8",
        )
        rc, raw_still_fresh = self._run_cli(["--check-stale", "--fail-on-stale", "--json"])
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(raw_still_fresh)["fresh"], 2)
        self.assertEqual(json.loads(raw_still_fresh)["stale"], [])

        # 4a. Theorem signature change invalidates `widget-security` and reports `theorem signature`.
        widget_path.write_text(
            orig_widget.replace(
                "theorem widget_secure (A : WidgetInput → Bool) (hHard : WidgetHard κ) :",
                "theorem widget_secure (A : WidgetInput → Bool) (hHard : WidgetHard κ) (hPos : κ > 0) :",
            ),
            encoding="utf-8",
        )
        rc, raw_sig_stale = self._run_cli(["--check-stale", "--json"])
        self.assertEqual(rc, 0)  # advisory default exit 0
        rep_sig = json.loads(raw_sig_stale)
        self.assertEqual([s["id"] for s in rep_sig["stale"]], ["widget-security"])
        self.assertTrue(rep_sig["stale"][0]["signature_changed"])
        self.assertIn("theorem signature", rep_sig["stale"][0]["changed"])

        rc_fail, _ = self._run_cli(["--check-stale", "--fail-on-stale"])
        self.assertEqual(rc_fail, 1)

        rc, md_stale_sig = self._run_cli(["--id", "widget-security", "--from-source"])
        self.assertEqual(rc, 0)
        self.assertIn("(STALE — changed: theorem signature)", md_stale_sig)
        rc, json_stale_sig = self._run_cli(["--id", "widget-security", "--from-source", "--json"])
        self.assertEqual(rc, 0)
        pkt_stale = json.loads(json_stale_sig)
        self.assertEqual(pkt_stale["meaning_hash"]["status"], "stale")
        self.assertIn(
            "meaning_hash_stale", {f["code"] for f in pkt_stale["assurance"]["risk_flags"]}
        )

        # 4b. Depth-1 opened definition change (`WidgetHard`) invalidates both entries & names it.
        widget_path.write_text(
            orig_widget.replace("def WidgetHard (n : ℕ) : Prop := n > 0", "def WidgetHard (n : ℕ) : Prop := n > 1"),
            encoding="utf-8",
        )
        rc, raw_d1_stale = self._run_cli(["--check-stale", "--json"])
        self.assertEqual(rc, 0)
        rep_d1 = json.loads(raw_d1_stale)
        stale_by_id = {s["id"]: s for s in rep_d1["stale"]}
        self.assertEqual(set(stale_by_id.keys()), {"widget-security", "widget-original-note"})
        self.assertFalse(stale_by_id["widget-security"]["signature_changed"])
        self.assertEqual(stale_by_id["widget-security"]["changed_deps"], ["Cslib.Crypto.WidgetHard"])
        self.assertEqual(stale_by_id["widget-original-note"]["changed_deps"], ["Cslib.Crypto.WidgetHard"])

        # Partial refresh (`--update-hashes --id widget-original-note`) updates ONLY that slug.
        rc, _ = self._run_cli(["--update-hashes", "--id", "widget-original-note"])
        self.assertEqual(rc, 0)
        rc, raw_partial = self._run_cli(["--check-stale", "--json"])
        self.assertEqual(rc, 0)
        rep_partial = json.loads(raw_partial)
        self.assertEqual(rep_partial["fresh"], 1)
        self.assertEqual([s["id"] for s in rep_partial["stale"]], ["widget-security"])

        # Restore Widget.lean and refresh full baseline before depth-2 check.
        widget_path.write_text(orig_widget, encoding="utf-8")
        base_path.write_text(orig_base, encoding="utf-8")
        rc, _ = self._run_cli(["--update-hashes"])
        self.assertEqual(rc, 0)

        # 4c. Depth-2 transitive definition change (`WidgetSeed` in `Base.lean`) invalidates ONLY
        # `widget-security` and names `Cslib.Crypto.WidgetSeed`.
        base_path.write_text(
            orig_base.replace(
                "  bits : List Bool",
                "  bits : List Bool\n  nonce : Nat",
            ),
            encoding="utf-8",
        )
        rc, raw_d2_stale = self._run_cli(["--check-stale", "--json"])
        self.assertEqual(rc, 0)
        rep_d2 = json.loads(raw_d2_stale)
        self.assertEqual([s["id"] for s in rep_d2["stale"]], ["widget-security"])
        self.assertEqual(rep_d2["stale"][0]["changed_deps"], ["Cslib.Crypto.WidgetSeed"])
        self.assertFalse(rep_d2["stale"][0]["signature_changed"])

        rc, md_d2 = self._run_cli(["--id", "widget-security", "--from-source"])
        self.assertEqual(rc, 0)
        self.assertIn("(STALE — changed: Cslib.Crypto.WidgetSeed)", md_d2)

        # 5. Custom `--hashes-file` reports unrecorded and removed entries cleanly.
        custom_hashes = self.root / "custom_hashes.json"
        custom_payload = {
            "schema_version": 1,
            "depth": 2,
            "entries": {
                "widget-security": snapshot["entries"]["widget-security"],
                "deleted-headline": {
                    "theorem": "Cslib.Crypto.deleted_thm",
                    "module": "CslibFrontier.Crypto.Deleted",
                    "meaning_hash": "0" * 64,
                    "sig_hash": "0" * 16,
                    "deps": {},
                },
            },
        }
        custom_hashes.write_text(json.dumps(custom_payload, indent=2), encoding="utf-8")
        rc, raw_custom = self._run_cli(
            ["--check-stale", "--hashes-file", str(custom_hashes), "--json"]
        )
        self.assertEqual(rc, 0)
        rep_custom = json.loads(raw_custom)
        self.assertEqual([s["id"] for s in rep_custom["stale"]], ["widget-security"])
        self.assertEqual([u["id"] for u in rep_custom["unrecorded"]], ["widget-original-note"])
        self.assertEqual([r["id"] for r in rep_custom["removed"]], ["deleted-headline"])

    def test_queue_surfaces_stale_headlines_at_top_including_human_reviewed(self):
        # Establish baseline where `widget-security` ranks #1 and `widget-original-note` ranks #2.
        rc, _ = self._run_cli(["--update-hashes"])
        self.assertEqual(rc, 0)
        rc, q_before_raw = self._run_cli(["--queue", "--top", "5", "--from-source", "--json"])
        self.assertEqual(rc, 0)
        q_before = json.loads(q_before_raw)
        self.assertEqual([r["id"] for r in q_before["queue"]], ["widget-security", "widget-original-note"])
        self.assertEqual(q_before["stale_in_queue"], 0)

        # Make ONLY the lower-ranked `widget-original-note` stale by changing its theorem signature.
        client_path = self.root / "CslibFrontier/Crypto/Client.lean"
        orig_client = client_path.read_text(encoding="utf-8")
        client_path.write_text(
            orig_client.replace(
                "theorem widget_client_cor : Cslib.Crypto.WidgetHard 1 := by decide",
                "theorem widget_client_cor : Cslib.Crypto.WidgetHard 2 := by decide",
            ),
            encoding="utf-8",
        )
        rc, q_after_raw = self._run_cli(["--queue", "--top", "5", "--from-source", "--json"])
        self.assertEqual(rc, 0)
        q_after = json.loads(q_after_raw)
        self.assertEqual(q_after["stale_in_queue"], 1)
        self.assertEqual(q_after["queue"][0]["id"], "widget-original-note")
        self.assertTrue(q_after["queue"][0]["stale"])
        self.assertEqual(q_after["queue"][0]["meaning_hash_status"], "stale")
        self.assertIn("theorem signature", q_after["queue"][0]["stale_changed"])

        rc, q_md = self._run_cli(["--queue", "--top", "5", "--from-source"])
        self.assertEqual(rc, 0)
        self.assertIn("| Stale |", q_md)
        self.assertIn("**STALE**", q_md)
        self.assertIn("STALE meaning hash", q_md)

        # A `human_reviewed` entry stays out of `--queue` while fresh, but re-enters when stale.
        reg_path = self.root / "CslibFrontierResults/Entries/Widget.lean"
        client_path.write_text(orig_client, encoding="utf-8")
        reg_path.write_text(
            reg_path.read_text(encoding="utf-8").replace(
                '  scope := "Original concrete non-vacuity observation."',
                '  review := .humanReviewed\n'
                '  reviewNote := "Jane Doe, 2026-12-01, verified directly."\n'
                '  scope := "Original concrete non-vacuity observation."',
            ),
            encoding="utf-8",
        )
        rc, _ = self._run_cli(["--update-hashes"])
        self.assertEqual(rc, 0)
        rc, q_human_fresh = self._run_cli(["--queue", "--top", "5", "--from-source", "--json"])
        self.assertEqual(rc, 0)
        self.assertEqual([r["id"] for r in json.loads(q_human_fresh)["queue"]], ["widget-security"])

        client_path.write_text(
            orig_client.replace("WidgetHard 1", "WidgetHard 3"),
            encoding="utf-8",
        )
        rc, q_human_stale = self._run_cli(["--queue", "--top", "5", "--from-source", "--json"])
        self.assertEqual(rc, 0)
        q_hs = json.loads(q_human_stale)["queue"]
        self.assertEqual(q_hs[0]["id"], "widget-original-note")
        self.assertTrue(q_hs[0]["stale"])
        self.assertEqual(q_hs[0]["review_status"], "human_reviewed")

    def test_real_repository_packet_smoke(self):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = ap.main(
                ["--id", "goldreich-fglss-constant-factor-hardness", "--depth", "1", "--from-source", "--json"],
                root=ap.ROOT,
            )
        self.assertEqual(rc, 0)
        pkt = json.loads(buf.getvalue())
        self.assertEqual(pkt["id"], "goldreich-fglss-constant-factor-hardness")
        self.assertEqual(pkt["area"], "complexity")
        self.assertEqual(pkt["review"]["status"], "external_agent_reviewed")
        self.assertFalse(pkt["review"]["human_verified"])
        self.assertEqual(pkt["location"]["registry_file"], "CslibFrontierResults/Entries/FGLSS.lean")
        self.assertEqual(len(pkt["theorems"]), 2)
        self.assertTrue(all(t["start_line"] is not None for t in pkt["theorems"]))
        self.assertGreaterEqual(len(pkt["sources"]), 2)
        self.assertEqual(len(pkt["meaning_hash"]["hash"]), 64)
        self.assertEqual(pkt["meaning_hash"]["status"], "depth_mismatch")

        buf2 = io.StringIO()
        with contextlib.redirect_stdout(buf2):
            rc2 = ap.main(
                ["--id", "goldreich-fglss-constant-factor-hardness", "--from-source", "--json"],
                root=ap.ROOT,
            )
        self.assertEqual(rc2, 0)
        pkt2 = json.loads(buf2.getvalue())
        self.assertEqual(pkt2["meaning_hash"]["status"], "fresh")
        self.assertEqual(pkt2["meaning_hash"]["depth"], 2)


if __name__ == "__main__":
    unittest.main()
