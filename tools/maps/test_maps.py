# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and repository-integration tests for `tools/maps/`."""

from __future__ import annotations

import json
import pathlib
import re
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))

import algorithms  # noqa: E402
import blueprints  # noqa: E402
import build as maps_build  # noqa: E402
import common  # noqa: E402
import crypto  # noqa: E402
import models  # noqa: E402
import pages  # noqa: E402
import reductions  # noqa: E402


def _make_synthetic_repo(root: pathlib.Path) -> pathlib.Path:
    """Create a minimal self-contained repository fixture exercising every extractor."""
    def write(rel: str, content: str) -> None:
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")

    write("references.bib", """
@book{BonehShoup2023,
  author = {Boneh, Dan and Shoup, Victor},
  title  = {A Graduate Course in Applied Cryptography},
  year   = {2023}
}
@article{Karp1972,
  author = {Karp, Richard M.},
  title  = {Reducibility Among Combinatorial Problems},
  year   = {1972},
  doi    = {10.1007/978-1-4684-2001-2_9}
}
""")
    write("guide/CslibFrontierGuide/NPCompleteness.lean", """
import VersoManual
import CslibFrontier.Computability.Complexity.Problems.Clique
#doc (Manual) "NP-Completeness" =>
%%%
tag := "np-completeness"
%%%
""")
    write("CslibFrontier/Computability/Complexity/Problems/ThreeSAT.lean", """
/-!
# 3-SAT

Boolean satisfiability in 3-CNF [Karp1972].
-/
public theorem polyTimeReducible_SAT_ThreeSAT : PolyTimeReducible encCNF encCNF SAT ThreeSAT := sorry
public theorem ThreeSAT_npComplete : NPComplete encCNF ThreeSAT := sorry
""")
    write("CslibFrontier/Computability/Complexity/Problems/Clique.lean", """
/-!
# Clique

Decision problem for k-cliques [Karp1972].
-/
structure CliqueInstance where
  /-- Input graph. -/
  graph : Graph
  /-- Target clique size. -/
  size : ℕ
  deriving DecidableEq

/-- Binary encoding of a clique instance as `(graph, size)`. -/
enc_structure encCliqueInstance : CliqueInstance where
  graph : encGraph, size : encNat

public theorem polyTimeReducible_ThreeSAT_Clique :
    PolyTimeReducible encCNF encCliqueInstance ThreeSAT Clique := sorry
public theorem Clique_npComplete : NPComplete encCliqueInstance Clique := sorry
public theorem Clique_levinHard : LevinHard Clique.npRelation := sorry
""")
    write("manual/programs-crypto-and-probability/assumptions.md", """# Assumptions inventory

## Group-based assumptions

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `PrimeOrderGroupFamily.DDH` | standard | [BonehShoup2023] Def. 10.6, p. 417 | Asymptotic uniform PPT. | [DDH.lean](../../CslibFrontierTests/Crypto/DDH.lean) `not_ddh_trivial` |
| `MyNovelAssumption` | novel | — | Novel to this library; locator not verified. | — |

## UOV and anonymous-credential game instances

- **Ordinary UOV:** finite experiment for oil-and-vinegar.

## Generic vocabulary

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `Game.Indistinguishable` | vocabulary | — | Generic two-world game notion. | — |
""")
    write("scripts/security_premises_baseline.json", json.dumps({
        "Cslib.Crypto.ElGamal.indcpa_elGamal": {
            "module": "CslibFrontier/Crypto/Computational/ElGamal.lean",
            "premises": ["hSetup"],
            "why": "Setup check tracked in baseline.",
        }
    }))
    write("scripts/reduction_witnesses_baseline.json", json.dumps({
        "Cslib.Crypto.ElGamal.badRed": {
            "module": "CslibFrontier/Crypto/Computational/ElGamal.lean",
            "kind": "gap",
            "headline": "Cslib.Crypto.ElGamal.indcpa_elGamal",
            "why": "tracked in #5293",
        }
    }))
    write("CslibFrontier/Crypto/Computational/ElGamal.lean", """
public def DDH : Prop := True
public theorem indcpa_elGamal (h : PrimeOrderGroupFamily.DDH F) :
    Encryption.INDCPA scheme := sorry
""")
    write("scripts/Cdcl.lean", "def main : IO Unit := pure ()\n")
    write("CslibFrontier/Algorithms/Lean/CDCL/Dimacs.lean", """
/-!
# Verified CDCL SAT Solver

Solves CNF formulas and emits LRAT certificates [Karp1972].

## Main results

* `answerFor_sound`: returned model satisfies the input CNF.
-/
public theorem answerFor_sound : True := trivial
""")
    write("CslibFrontier/Algorithms/WordRAM/Dijkstra.lean", """
/-!
# Word-RAM Dijkstra

Single-source shortest paths on the certified Word RAM.
-/
public theorem executes_dijkstra : True := trivial
""")
    write("ROADMAP.md", """# Roadmap

## Programs

| Program | Issues |
| --- | --- |
| Frontier program: ambitious landmarks | [#897](https://github.com/cslib-community/cslib-frontier/issues/897) |

### Landmark theorems, in priority order

1. [Williams's NEXP ⊄ ACC⁰](roadmap/circuits.md) ([#889](https://github.com/cslib-community/cslib-frontier/issues/889))

### Optional landmark projects

- **MIP\\* = RE — optional, large** ([#6105](https://github.com/cslib-community/cslib-frontier/issues/6105)): Tensor-product strategies.
""")
    write("roadmap/circuits.md", """# Circuits and algebraic complexity

## Lower bounds

- **Williams's NEXP ⊄ ACC⁰** ([#889](https://github.com/cslib-community/cslib-frontier/issues/889)): Prove circuit lower bounds from derandomized satisfiability.
""")
    write("results/arora-barak-2007.md", """# Arora–Barak audit

Tracked in [#4771](https://github.com/cslib-community/cslib-frontier/issues/4771).

## Chapter 7

| Item | Page | Disposition |
|---|---|---|
| 7.41, expander Chernoff | 145 / 161 | **Covered (corrected statement); source issue.** Printed positive exponent; fixed by `Cslib.RotationMap.chernoff_le` in [Chernoff.lean](../CslibFrontier/Foundations/Chernoff.lean). |
| 7.35, random expander | 140 / 156 | **Source issue.** Printed constant impossible; formal counterexample in [ExpTest.lean](../CslibFrontierTests/ExpTest.lean). |
""")
    write("results/extra-book-exercises.md", """# Extra Book — Exercises

| Exercise | Page | Class | Endpoint |
|---|---|---|---|
| 3 §4 | 42 / 50 | **S** | **Source issue:** missing nonemptiness hypothesis. |
""")
    return root


class SyntheticExtractorTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = _make_synthetic_repo(pathlib.Path(self._tmp.name))
        self.bib = common.load_bibliography(self.root)
        self.guide = common.load_guide_links(self.root)
        self.doc = common.DocIndex.empty()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_reductions_and_enc_structure(self) -> None:
        res = reductions.extract(self.root, self.doc, self.bib, self.guide)
        pids = {p["id"] for p in res["problems"]}
        self.assertTrue({"SAT", "ThreeSAT", "Clique"}.issubset(pids))
        pairs = {(e["from"], e["to"]) for e in res["edges"]}
        self.assertIn(("SAT", "ThreeSAT"), pairs)
        self.assertIn(("ThreeSAT", "Clique"), pairs)
        clique = next(p for p in res["problems"] if p["id"] == "Clique")
        self.assertIn("NP-complete", clique["classes"])
        self.assertTrue(clique["levinHard"])
        self.assertEqual(clique["guide"]["href"], "../guide/NP-Completeness/#np-completeness")
        self.assertEqual(len(res["encodings"]), 1)
        enc = res["encodings"][0]
        self.assertEqual(enc["name"], "encCliqueInstance")
        self.assertEqual([f["name"] for f in enc["fields"]], ["graph", "size"])
        self.assertEqual([f["framed"] for f in enc["fields"]], [True, False])

    def test_crypto_assumptions_and_baselines(self) -> None:
        res = crypto.extract(self.root, self.doc, self.bib)
        self.assertEqual(res["stats"]["assumptions"], 3)
        self.assertEqual(res["stats"]["sections"], 3)
        self.assertEqual(res["stats"]["standard"], 1)
        self.assertEqual(res["stats"]["novel"], 1)
        self.assertEqual(res["stats"]["vocabulary"], 1)
        self.assertEqual(res["stats"]["locatorUnverified"], 1)
        self.assertEqual(res["stats"]["withNonvacuity"], 1)
        self.assertEqual(res["stats"]["securityTheorems"], 1)
        thm = res["theorems"][0]
        self.assertIsNotNone(thm["premiseFlag"])
        self.assertTrue(thm["reductionGap"])
        self.assertIn("PrimeOrderGroupFamily.DDH", thm["assumptions"])

    def test_algorithms_models_and_cli(self) -> None:
        res = algorithms.extract(self.root, self.doc, self.bib, self.guide)
        by_id = {e["id"]: e for e in res["entries"]}
        self.assertEqual(by_id["Algorithms/Lean/CDCL"]["model"], "Pure Executable Lean")
        self.assertEqual(by_id["Algorithms/Lean/CDCL"]["cli"]["exe"], "cdcl")
        self.assertIn("Karp1972", res["bib"])
        self.assertEqual(by_id["Algorithms/WordRAM/Dijkstra"]["model"], "Certified Word RAM")

    def test_blueprints_and_errata_support_escaped_titles_and_new_books(self) -> None:
        bp = blueprints.extract_blueprints(self.root)
        self.assertEqual(len(bp["landmarks"]), 1)
        self.assertEqual(bp["landmarks"][0]["issues"], [889])
        self.assertEqual(len(bp["optional"]), 1)
        self.assertEqual(bp["optional"][0]["title"], "MIP* = RE")
        self.assertEqual(bp["stats"]["directions"], 1)

        err = blueprints.extract_errata(self.root, self.doc)
        self.assertEqual(err["stats"]["books"], 2)
        self.assertEqual(err["stats"]["total"], 3)
        self.assertEqual(err["stats"]["corrected"], 1)
        self.assertEqual(err["stats"]["sourceIssue"], 2)
        self.assertEqual(err["stats"]["counterexamples"], 1)
        ab = next(b for b in err["books"] if b["id"] == "arora-barak-2007")
        self.assertEqual(ab["trackingIssues"][0], 4771)

    def test_doc_index_resolves_exact_anchors_and_pages_emit_search_index(self) -> None:
        idx_file = self.root / "decl.bmp"
        idx_file.write_text(json.dumps({
            "declarations": {
                "Cslib.Complexity.Clique_npComplete": {
                    "kind": "theorem",
                    "docLink": "./CslibFrontier/Computability/Complexity/Problems/Clique.html#Cslib.Complexity.Clique_npComplete",
                }
            }
        }), encoding="utf-8")
        out_dir = self.root / "out"
        summary = maps_build.build_all(
            repo=self.root, output=out_dir, index_path=idx_file, strict_models=False,
        )
        self.assertEqual(summary["reductions"]["encodings"], 1)
        for slug in pages.PAGES:
            html_file = out_dir / f"{slug}.html"
            self.assertTrue(html_file.is_file(), f"missing {slug}.html")
            txt = html_file.read_text(encoding="utf-8")
            self.assertNotIn("</script></script>", txt)
            m = re.search(r'<script id="data" type="application/json">(.*?)</script>', txt)
            self.assertIsNotNone(m)
            payload = json.loads(m.group(1))
            self.assertTrue(payload["meta"]["hasIndex"])
        red_html = (out_dir / "reductions.html").read_text(encoding="utf-8")
        self.assertIn("#Cslib.Complexity.Clique_npComplete", red_html)
        search = json.loads((out_dir / "search-index.json").read_text(encoding="utf-8"))
        self.assertGreater(len(search), 0)
        for item in search:
            self.assertEqual(set(item), {"title", "kind", "subtitle", "url", "keywords"})
            self.assertTrue(item["url"].startswith("maps/"))


class LiveRepositoryTests(unittest.TestCase):
    """Fast checks against the actual `cslib-frontier` checkout."""

    def test_models_and_bridges_all_exist_in_repository(self) -> None:
        if not (REPO / "CslibFrontier").is_dir():
            self.skipTest("CslibFrontier/ not present")
        res = models.extract(REPO, common.DocIndex.empty(), common.load_guide_links(REPO), strict=True)
        self.assertEqual(len(res["models"]), len(models.MODEL_SPECS))
        self.assertEqual(len(res["bridges"]), len(models.BRIDGE_SPECS))
        for m in res["models"]:
            self.assertGreater(m["modules"], 0, f"model {m['id']} has 0 modules")
        for b in res["bridges"]:
            self.assertIsNotNone(b["line"])
            self.assertGreater(b["line"], 0)

    def test_assumptions_inventory_parses_all_sections_and_rows(self) -> None:
        inv = REPO / crypto.ASSUMPTIONS_REL
        if not inv.is_file():
            self.skipTest("assumptions.md not present")
        bib = common.load_bibliography(REPO)
        rows, secs = crypto.parse_assumptions_md(inv.read_text(encoding="utf-8"), bib)
        self.assertGreaterEqual(len(secs), 11)
        self.assertGreaterEqual(len(rows), 180)
        statuses = {r["status"] for r in rows}
        self.assertEqual(statuses, {"standard", "novel", "vocabulary"})

    def test_errata_and_roadmap_parse_live_files(self) -> None:
        if not (REPO / "ROADMAP.md").is_file():
            self.skipTest("ROADMAP.md not present")
        bp = blueprints.extract_blueprints(REPO)
        self.assertGreaterEqual(bp["stats"]["landmarks"], 7)
        self.assertGreaterEqual(bp["stats"]["optional"], 4)
        self.assertGreaterEqual(bp["stats"]["programs"], 10)
        self.assertGreaterEqual(bp["stats"]["directions"], 200)

        err = blueprints.extract_errata(REPO, common.DocIndex.empty())
        self.assertGreaterEqual(err["stats"]["books"], 4)
        self.assertGreaterEqual(err["stats"]["total"], 50)
        self.assertGreater(err["stats"]["corrected"], 0)


if __name__ == "__main__":
    unittest.main()
