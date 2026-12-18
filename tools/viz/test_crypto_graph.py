#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Tests for `tools/viz/crypto_graph.py` and `site_shell.py` integration."""

from __future__ import annotations

from collections import defaultdict, deque
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"

for p in (str(HERE), str(SCRIPTS_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import crypto_graph as cg  # noqa: E402
import site_shell  # noqa: E402

DATA_SCRIPT_RE = re.compile(
    r'<script\s+id="data"\s+type="application/json">(.*?)</script>',
    re.DOTALL,
)


def _write(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def _seed_synthetic_repo(root: Path) -> None:
    """Create a self-contained synthetic crypto repository fixture."""
    _write(
        root / "manual/programs-crypto-and-probability/assumptions.md",
        """# Assumptions inventory

## Group-based assumptions

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `PrimeOrderGroupFamily.DDH` | standard | [BonehShoup2023] Attack Game 10.6, p. 410 | Any setup law; implies `DiscreteLog`. | [AssumptionNonvacuity.lean](../../CslibFrontierTests/Crypto/AssumptionNonvacuity.lean) `not_ddh_const` |
| `ToyScheme.NovelHard` | novel | — | Novel to this library (locator not verified); used for toy OPRF reduction. | [ToyNonvacuity.lean](../../CslibFrontierTests/Crypto/ToyNonvacuity.lean) `not_novel_const` |

## Generic vocabulary

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `Game.Indistinguishable` | vocabulary | [BonehShoup2023] Definition 2.3 | Generic game indistinguishability predicate. | — |
""",
    )

    _write(
        root / "scripts/reduction_witnesses_baseline.json",
        json.dumps(
            {
                "Cslib.Crypto.ToyOPRF.oprfToDDH": {
                    "module": "CslibFrontier/Crypto/Protocols/OPRF/RFC9497/Spec.lean",
                    "kind": "via_certified_program",
                    "program": "Cslib.Crypto.ToyOPRF.oprfToDDHWord",
                    "certificate": "Cslib.Crypto.ToyOPRF.isOraclePPT_oprfToDDHWord",
                    "equality": "Cslib.Crypto.ToyOPRF.eval_oprfToDDHWord_eq",
                    "headline": "Cslib.Crypto.PrimeOrderGroupFamily.DDH.rfc9497_secure",
                    "why": "Typed RFC 9497 OPRF reduction certified by word program under PrimeOrderGroupFamily.DDH.",
                },
                "Cslib.Crypto.ToyGap.uncertifiedStep": {
                    "module": "CslibFrontier/Crypto/Protocols/ToyProto/Core.lean",
                    "kind": "gap",
                    "why": "Pending runtime certificate for ToyScheme.NovelHard reduction.",
                },
                "Cslib.Crypto.ToyGame.infoTheoretic": {
                    "module": "CslibFrontier/Crypto/Game/Toy.lean",
                    "kind": "exempt",
                    "why": "Information-theoretic helper, not a computational reduction.",
                },
            },
            indent=2,
        ),
    )

    _write(
        root / "CslibFrontier/Crypto/Game/Toy.lean",
        """/-!
# Toy security games
Generic game definitions for synthetic testing.
-/
namespace Cslib.Crypto.Game
def Indistinguishable : Prop := True
end Cslib.Crypto.Game
""",
    )

    _write(
        root / "CslibFrontier/Crypto/Computational/DiffieHellman/Basic.lean",
        """import CslibFrontier.Crypto.Game.Toy
/-!
# Prime-order group Diffie-Hellman assumptions
Defines DDH over prime-order group families.
-/
namespace Cslib.Crypto.PrimeOrderGroupFamily
def DDH : Prop := True
theorem isPPT_dhHelper : True := trivial
end Cslib.Crypto.PrimeOrderGroupFamily
""",
    )

    _write(
        root / "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean",
        """/-!
# FIPS 202 Keccak and SHAKE
Executable Keccak sponge and SHAKE128/256 hash functions.
-/
namespace Cslib.Crypto.Keccak
def shake128 (x : Nat) : Nat := x
end Cslib.Crypto.Keccak
""",
    )

    _write(
        root / "CslibFrontier/Crypto/Protocols/ToyProto/Core.lean",
        """import CslibFrontier.Crypto.Computational.DiffieHellman.Basic
/-!
# Toy protocol with novel assumption and reduction gap
Contains a closing script tag </script> to verify safe JSON escaping.
-/
namespace Cslib.Crypto.ToyScheme
def NovelHard : Prop := True
theorem toy_secure (h : NovelHard) : True := trivial
end Cslib.Crypto.ToyScheme
""",
    )

    _write(
        root / "CslibFrontier/Crypto/Protocols/OPRF/RFC9497/Spec.lean",
        """import CslibFrontier.Crypto.Computational.DiffieHellman.Basic
import CslibFrontier.Crypto.Primitives.Hash.Keccak
/-!
# RFC 9497 OPRF specification and DDH security
Implements RFC 9497 blind evaluation and proves security from DDH.
-/
namespace Cslib.Crypto.ToyOPRF
theorem isOraclePPT_oprfToDDHWord : True := trivial
theorem rfc9497_secure (h : Cslib.Crypto.PrimeOrderGroupFamily.DDH) : True := trivial
end Cslib.Crypto.ToyOPRF
""",
    )

    _write(
        root / "CslibFrontierResults/Entries/ToyRFC9497.lean",
        """import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec

register_result "toy-rfc9497-oprf" where
  title := "RFC 9497 OPRF security from DDH"
  topic := "cryptography"
  sources := [
    { paper := RFC9497,
      theorem := "Section 3.3",
      locator := "p. 14" }
  ]
  theorems := [
    Cslib.Crypto.ToyOPRF.rfc9497_secure
  ]
""",
    )

    _write(
        root / "CslibFrontierTests/Crypto/RFC9497.lean",
        """import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
/-!
# RFC 9497 test vector suite
Known-answer checks for RFC 9497 wire framing.
-/
example : 1 + 1 = 2 := by decide
""",
    )

    _write(
        root / "CslibFrontierTests/Crypto/AssumptionNonvacuity.lean",
        """import CslibFrontier.Crypto.Computational.DiffieHellman.Basic
/-!
# DDH nonvacuity witness
-/
theorem not_ddh_const : True := trivial
""",
    )

    _write(
        root / "CslibFrontierTests/Crypto/ToyNonvacuity.lean",
        """import CslibFrontier.Crypto.Protocols.ToyProto.Core
theorem not_novel_const : True := trivial
""",
    )


class TestCryptoGraphRealRepo(unittest.TestCase):
    """Validate real-repository invariants across the full CslibFrontier/Crypto tree."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.data = cg.build_crypto_graph_data(REPO_ROOT)

    def test_summary_and_tiers_nonempty(self) -> None:
        s = self.data["summary"]
        self.assertGreater(s["totalCryptoModules"], 1000)
        self.assertGreater(s["totalNodes"], 500)
        self.assertGreater(s["totalEdges"], 1000)
        self.assertGreater(s["assumptionCounts"]["standard"], 100)
        self.assertGreater(s["assumptionCounts"]["novel"], 50)
        self.assertGreater(s["assumptionCounts"]["vocabulary"], 20)
        self.assertGreaterEqual(s["assumptionCounts"]["locatorUnverified"], 1)
        self.assertGreater(s["tierCounts"]["primitive"], 100)
        self.assertGreater(s["tierCounts"]["protocol"], 100)
        self.assertGreater(s["standardsCount"], 15)
        self.assertGreater(s["registeredResultsCount"], 100)
        self.assertGreater(s["testCounts"]["vectorTestFiles"], 10)
        self.assertGreater(s["testCounts"]["nodesWithVectors"], 10)
        self.assertGreater(s["testCounts"]["nodesTested"], 100)

    def test_reduction_witnesses_match_baseline_file(self) -> None:
        raw_baseline = json.loads(
            (REPO_ROOT / "scripts/reduction_witnesses_baseline.json").read_text(encoding="utf-8")
        )
        self.assertEqual(len(self.data["reductionWitnesses"]), len(raw_baseline))
        pc = self.data["summary"]["pptCounts"]
        self.assertEqual(pc["baselineTotal"], len(raw_baseline))
        self.assertEqual(
            pc["baselineViaCertified"] + pc["baselineGap"] + pc["baselineExempt"],
            len(raw_baseline),
        )
        self.assertGreater(pc["certified"], 100)
        self.assertGreater(pc["gap"], 0)

    def test_zero_dangling_edges_and_acyclic_dag(self) -> None:
        node_ids = {n["id"] for n in self.data["nodes"]}
        self.assertEqual(len(node_ids), len(self.data["nodes"]), "Duplicate node IDs found")

        adj: dict[str, list[str]] = defaultdict(list)
        indeg: dict[str, int] = {nid: 0 for nid in node_ids}
        for e in self.data["edges"]:
            self.assertIn(e["source"], node_ids, f"Dangling edge source: {e}")
            self.assertIn(e["target"], node_ids, f"Dangling edge target: {e}")
            self.assertNotEqual(e["source"], e["target"], f"Self-loop edge: {e}")
            if e.get("acyclic", True):
                adj[e["source"]].append(e["target"])
                indeg[e["target"]] += 1

        # Kahn's algorithm confirms acyclic edges form a strict DAG.
        q = deque(nid for nid, d in indeg.items() if d == 0)
        visited = 0
        while q:
            cur = q.popleft()
            visited += 1
            for nxt in adj[cur]:
                indeg[nxt] -= 1
                if indeg[nxt] == 0:
                    q.append(nxt)
        self.assertEqual(visited, len(node_ids), "Cycle detected in acyclic edge subset")

    def test_exact_assumption_cones_for_flagship_standards(self) -> None:
        by_id = {n["id"]: n for n in self.data["nodes"]}

        mldsa = by_id["component:Crypto.Computational.MLDSA"]
        self.assertEqual(mldsa["tier"], "standard")
        self.assertIn("FIPS 204", mldsa["standardTags"])
        self.assertEqual(mldsa["pptStatus"], "gap")
        self.assertEqual(mldsa["testCoverage"], "vectors")
        mldsa_exact = set(mldsa.get("exactAssumptions", []))
        self.assertIn("assumption:DecisionModuleLWEWith", mldsa_exact)
        self.assertIn("assumption:HermiteModuleSIS", mldsa_exact)
        self.assertNotIn("assumption:DecodablePrimeOrderGroupFamily.GapCDH", mldsa_exact)

        dhkem = by_id["component:Crypto.Computational.DiffieHellman.GapCDH"]
        self.assertEqual(dhkem["tier"], "standard")
        self.assertIn("RFC 9180", dhkem["standardTags"])
        self.assertEqual(dhkem["pptStatus"], "certified")
        dhkem_exact = set(dhkem.get("exactAssumptions", []))
        self.assertIn("assumption:DecodablePrimeOrderGroupFamily.GapCDH", dhkem_exact)
        self.assertIn("assumption:PrimeOrderGroupFamily.CDH", dhkem_exact)

    def test_deterministic_json_output(self) -> None:
        again = cg.build_crypto_graph_data(REPO_ROOT)
        self.assertEqual(
            json.dumps(self.data, separators=(",", ":")),
            json.dumps(again, separators=(",", ":")),
        )


class TestCryptoGraphSyntheticFixtures(unittest.TestCase):
    """Verify every parser and end-to-end HTML/site_shell pipeline on synthetic fixtures."""

    def test_synthetic_extraction_html_and_idempotency(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            out = Path(tmp) / "out"
            _seed_synthetic_repo(root)

            data = cg.build_crypto_graph_data(root)
            s = data["summary"]
            self.assertEqual(s["assumptionCounts"]["total"], 3)
            self.assertEqual(s["assumptionCounts"]["standard"], 1)
            self.assertEqual(s["assumptionCounts"]["novel"], 1)
            self.assertEqual(s["assumptionCounts"]["vocabulary"], 1)
            self.assertEqual(s["assumptionCounts"]["locatorVerified"], 2)
            self.assertEqual(s["assumptionCounts"]["locatorUnverified"], 1)
            self.assertEqual(s["registeredResultsCount"], 1)

            by_id = {n["id"]: n for n in data["nodes"]}
            oprf = by_id["component:Crypto.Protocols.OPRF.RFC9497"]
            self.assertEqual(oprf["tier"], "standard")
            self.assertIn("RFC 9497", oprf["standardTags"])
            self.assertEqual(oprf["pptStatus"], "certified")
            self.assertEqual(oprf["testCoverage"], "vectors")
            self.assertEqual(len(oprf["results"]), 1)
            self.assertEqual(oprf["results"][0]["id"], "toy-rfc9497-oprf")
            self.assertIn("assumption:PrimeOrderGroupFamily.DDH", oprf["directAssumptions"])

            toy_proto = by_id["component:Crypto.Protocols.ToyProto"]
            self.assertEqual(toy_proto["tier"], "protocol")
            self.assertEqual(toy_proto["pptStatus"], "gap")
            self.assertIn("assumption:ToyScheme.NovelHard", toy_proto["directAssumptions"])

            toy_game = by_id["component:Crypto.Game"]
            self.assertEqual(toy_game["tier"], "primitive")
            self.assertEqual(toy_game["pptStatus"], "exempt")

            keccak = by_id["component:Crypto.Primitives.Hash.Keccak"]
            self.assertEqual(keccak["tier"], "standard")
            self.assertIn("FIPS 202", keccak["standardTags"])

            # End-to-end HTML write + XSS breakout escaping + idempotency.
            html_path = cg.write_crypto_graph_page(
                out, root, sha="abcdef123456", timestamp=1700000000
            )
            self.assertEqual(html_path, out / "crypto-graph.html")
            self.assertTrue((out / "crypto-graph.js").is_file())
            self.assertTrue((out / "viz.css").is_file())
            self.assertTrue((out / "viz.js").is_file())

            first_html = html_path.read_text(encoding="utf-8")
            self.assertIn('<link rel="stylesheet" href="viz.css">', first_html)
            self.assertIn('<script src="viz.js"></script>', first_html)
            self.assertIn('<script src="crypto-graph.js"></script>', first_html)
            # Ensure literal `</script>` inside docstring was escaped as `\u003c/script>`.
            m = DATA_SCRIPT_RE.search(first_html)
            self.assertIsNotNone(m)
            self.assertNotIn("</script>", m.group(1))
            parsed = json.loads(m.group(1))
            self.assertEqual(parsed["meta"]["sha"], "abcdef123456")
            self.assertEqual(parsed["graph"]["summary"]["standardsCount"], 2)

            # Second write produces byte-identical HTML.
            cg.write_crypto_graph_page(out, root, sha="abcdef123456", timestamp=1700000000)
            self.assertEqual(first_html, html_path.read_text(encoding="utf-8"))

    def test_crypto_graph_standalone_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            out = Path(tmp) / "site"
            _seed_synthetic_repo(root)
            proc = subprocess.run(
                [
                    sys.executable,
                    str(HERE / "crypto_graph.py"),
                    "--repo",
                    str(root),
                    "--out",
                    str(out),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
            self.assertTrue((out / "crypto-graph.html").is_file())
            self.assertTrue((out / "crypto-graph.js").is_file())
            self.assertTrue((out / "viz.css").is_file())
            self.assertTrue((out / "viz.js").is_file())
            self.assertIn("crypto-graph.html", proc.stdout)

    def test_build_py_registers_crypto_graph_hook(self) -> None:
        build_src = (HERE / "build.py").read_text(encoding="utf-8")
        self.assertIn("import crypto_graph", build_src)
        self.assertIn('"crypto_graph"', build_src)
        self.assertIn("crypto_graph.write_crypto_graph_page", build_src)

    @unittest.skipUnless(
        importlib.util.find_spec("matplotlib") is not None,
        "tools/viz/build.py requires tools/viz/requirements.txt (matplotlib)",
    )
    def test_build_py_only_crypto_graph_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            out = Path(tmp) / "site"
            _seed_synthetic_repo(root)
            proc = subprocess.run(
                [
                    sys.executable,
                    str(HERE / "build.py"),
                    "--only",
                    "crypto_graph",
                    "--repo",
                    str(root),
                    "--out",
                    str(out),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
            self.assertTrue((out / "crypto-graph.html").is_file())
            self.assertTrue((out / "crypto-graph.js").is_file())

    def test_site_shell_integration_and_idempotency(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            docs = Path(tmp) / "docs"
            _seed_synthetic_repo(root)
            _write(root / "references.bib", "@misc{BonehShoup2023, title={GCA}, year={2023}}\n")
            _write(root / "manual/README.md", "# Manual\n")
            _write(root / "manual/COMMANDS.md", "# Commands\n")
            _write(root / "manual/BUILD.md", "# Build\n")
            _write(root / "manual/workflows/index.md", "# Workflows\n")

            # Seed minimal doc-gen4 + viz directory containing crypto-graph.html.
            _write(
                docs / "index.html",
                "<!doctype html><html><head><title>API</title></head><body>"
                '<nav id="nav_toggle"></nav><main>API index</main></body></html>',
            )
            _write(docs / "navbar.html", '<nav><a href="./index.html">Home</a></nav>')
            _write(
                docs / "viz/index.html",
                '<!doctype html><html><head><title>Viz</title><link rel="stylesheet" href="viz.css">'
                "</head><body><main>Briefing</main>"
                '<script id="data" type="application/json">{"meta":{"sha":"1234567890ab","time":1700000000,"repoUrl":"https://github.com/cslib-community/cslib-frontier","apiRoot":"../","libRoot":"CslibFrontier","areas":["Crypto"]}}</script>'
                "</body></html>",
            )
            cg.write_crypto_graph_page(docs / "viz", root, sha="1234567890ab", timestamp=1700000000)

            site_shell.build_site_shell(docs, repo=root, sha="1234567890ab")

            cg_html = (docs / "viz/crypto-graph.html").read_text(encoding="utf-8")
            self.assertIn('data-csf-surface="viz"', cg_html)
            self.assertIn('data-csf-root="../"', cg_html)
            self.assertIn('id="csf-topbar"', cg_html)
            self.assertIn('href="../viz/crypto-graph.html" aria-current="page">Crypto Graph</a>', cg_html)
            # Embedded JSON remains valid after shell injection.
            m = DATA_SCRIPT_RE.search(cg_html)
            self.assertIsNotNone(m)
            self.assertEqual(json.loads(m.group(1))["graph"]["schemaVersion"], 1)

            # Homepage, navbar, and unified search index all link `viz/crypto-graph.html`.
            home_html = (docs / "index.html").read_text(encoding="utf-8")
            self.assertIn('href="viz/crypto-graph.html"', home_html)
            navbar_html = (docs / "navbar.html").read_text(encoding="utf-8")
            self.assertIn('href="./viz/crypto-graph.html"', navbar_html)
            search_items = json.loads((docs / "site-search.json").read_text(encoding="utf-8"))
            self.assertIn("viz/crypto-graph.html", {row["url"] for row in search_items})

            # Second site_shell pass is idempotent on crypto-graph.html.
            site_shell.build_site_shell(docs, repo=root, sha="1234567890ab")
            self.assertEqual(cg_html, (docs / "viz/crypto-graph.html").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
