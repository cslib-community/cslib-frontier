# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for Living Textbook & Standards Editions (`tools/viz/editions.py`)."""

from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

VIZ_DIR = Path(__file__).resolve().parent
REPO_ROOT = VIZ_DIR.parents[1]
if str(VIZ_DIR) not in sys.path:
    sys.path.insert(0, str(VIZ_DIR))

import audits  # noqa: E402
import editions  # noqa: E402
import history as h  # noqa: E402
import repo_meta as rm  # noqa: E402
import site_data as sd  # noqa: E402
import standards  # noqa: E402


class EditionsHelperTests(unittest.TestCase):
    def test_counterexample_index_zero_false_positives(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "CslibFrontier/Crypto/KEM/FO").mkdir(parents=True)
            (repo / "CslibFrontier/Util").mkdir(parents=True)
            (repo / "CslibFrontier/Languages").mkdir(parents=True)

            # Utility module imported by necessity file across subsystems (must NOT be linked).
            (repo / "CslibFrontier/Util/Nat.lean").write_text(
                "namespace Cslib.Util\ntheorem nat_helper : True := trivial\nend Cslib.Util\n",
                encoding="utf-8",
            )
            # Target module directly imported by sibling SpreadNecessity.lean.
            (repo / "CslibFrontier/Crypto/KEM/FO/Transform.lean").write_text(
                "namespace Cslib.Crypto.FO\n"
                "/-- FO security theorem. -/\n"
                "theorem fo_indcca (n : Nat) : n = n := rfl\n"
                "end Cslib.Crypto.FO\n",
                encoding="utf-8",
            )
            # Unimported sibling in same directory (must NOT be linked).
            (repo / "CslibFrontier/Crypto/KEM/FO/Unrelated.lean").write_text(
                "namespace Cslib.Crypto.FO\n"
                "theorem fo_unrelated : True := trivial\n"
                "end Cslib.Crypto.FO\n",
                encoding="utf-8",
            )
            # Dedicated sibling necessity module importing Transform + Util.Nat.
            (repo / "CslibFrontier/Crypto/KEM/FO/SpreadNecessity.lean").write_text(
                "import CslibFrontier.Crypto.KEM.FO.Transform\n"
                "import CslibFrontier.Util.Nat\n"
                "namespace Cslib.Crypto.FO\n"
                "theorem spread_necessity_counterexample : True := trivial\n"
                "end Cslib.Crypto.FO\n",
                encoding="utf-8",
            )
            # Same-module counterexample theorem.
            (repo / "CslibFrontier/Languages/Regularity.lean").write_text(
                "namespace Cslib.Language\n"
                "theorem pumping_lemma : True := trivial\n"
                "theorem pumping_converse_counterexample : True := trivial\n"
                "end Cslib.Language\n",
                encoding="utf-8",
            )

            lib_paths = sorted(
                p.relative_to(repo).as_posix()
                for p in (repo / "CslibFrontier").rglob("*.lean")
            )
            lib = rm.LibraryIndex(repo, lib_paths)
            ce = editions.counterexample_index(repo, lib)

            # Transform gets SpreadNecessity via direct sibling import.
            self.assertIn("Crypto.KEM.FO.Transform", ce)
            self.assertEqual(
                ce["Crypto.KEM.FO.Transform"][0][:2],
                ["Cslib.Crypto.FO.spread_necessity_counterexample", "Crypto.KEM.FO.SpreadNecessity"],
            )
            # Utility across subsystems and unimported sibling are NOT linked.
            self.assertNotIn("Util.Nat", ce)
            self.assertNotIn("Crypto.KEM.FO.Unrelated", ce)
            # Same-module counterexample theorem is indexed on Languages.Regularity.
            self.assertIn("Languages.Regularity", ce)
            self.assertEqual(
                ce["Languages.Regularity"][0][:2],
                ["Cslib.Language.pumping_converse_counterexample", "Languages.Regularity"],
            )
            # Excluding the counterexample's own name filters it out cleanly.
            self.assertEqual(
                editions.counterexamples_for_modules(
                    ce,
                    ["Languages.Regularity"],
                    exclude_names=["pumping_converse_counterexample"],
                ),
                [],
            )

    def test_extract_decl_sigs_and_truncation(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "CslibFrontier/Algorithms/Graph").mkdir(parents=True)
            (repo / "CslibFrontier/Algorithms/Graph/BFS.lean").write_text(
                "namespace Cslib.Graph\n"
                "/-- BFS computes shortest-path distances. -/\n"
                "theorem bfs_shortest (n : Nat) : n = n := by\n"
                "  rfl\n"
                "end Cslib.Graph\n",
                encoding="utf-8",
            )
            lib = rm.LibraryIndex(repo, ["CslibFrontier/Algorithms/Graph/BFS.lean"])
            sigs = editions.extract_decl_sigs(
                repo,
                lib,
                [("CslibFrontier.Algorithms.Graph.BFS", "Cslib.Graph.bfs_shortest")],
                max_sig_chars=200,
                include_doc=True,
            )
            key = "CslibFrontier.Algorithms.Graph.BFS:Cslib.Graph.bfs_shortest"
            self.assertIn(key, sigs)
            line, sig, doc = sigs[key]
            self.assertEqual(line, 3)
            self.assertIn("theorem bfs_shortest (n : Nat) : n = n", sig)
            self.assertEqual(doc, "BFS computes shortest-path distances.")

            short = editions.extract_decl_sigs(
                repo,
                lib,
                [("CslibFrontier.Algorithms.Graph.BFS", "Cslib.Graph.bfs_shortest")],
                max_sig_chars=24,
                include_doc=False,
            )
            self.assertEqual(len(short[key]), 2)
            self.assertTrue(short[key][1].endswith("…"))
            self.assertLessEqual(len(short[key][1]), 24)
            self.assertEqual(editions.extract_decl_sigs(repo, None, [(key, key)]), {})

    def test_playground_modules_live_repo_verified(self):
        pg = editions.playground_modules(REPO_ROOT)
        self.assertGreaterEqual(len(pg), 20)
        # Verify exact short module keys (no CslibFrontier. prefix) and real files on disk.
        for short_mod, entry in pg.items():
            self.assertFalse(short_mod.startswith("CslibFrontier."))
            self.assertEqual(len(entry), 2)
            lab_id, lab_title = entry
            self.assertTrue(lab_id and lab_title)
            mod_path = REPO_ROOT / "CslibFrontier" / (short_mod.replace(".", "/") + ".lean")
            self.assertTrue(mod_path.is_file(), f"Missing module for playground link: {mod_path}")
            js_path = REPO_ROOT / "tools" / "playground" / "site" / f"{lab_id}.js"
            self.assertTrue(js_path.is_file(), f"Missing lab JS for {lab_id}")
        # Tie-breaking prefers the owning subsystem lab for shared modules.
        self.assertEqual(pg["Languages.SQL.JoinSize"][0], "sql")
        self.assertEqual(pg["Computability.Streaming.Frequency"][0], "streaming")
        self.assertEqual(pg["Algorithms.Lean.StableMatching.Basic"][0], "matching")
        self.assertEqual(pg["Logics.Propositional.CNF.LRAT"][0], "sat")
        self.assertEqual(pg["Computability.Complexity.Problems.ThreeSAT"][0], "reductions")

    def test_textbooks_and_standards_living_edition_payloads(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "CslibFrontier/Languages/SQL").mkdir(parents=True)
            (repo / "CslibFrontier/Crypto/Protocols/OPRF").mkdir(parents=True)
            (repo / "results").mkdir(parents=True)
            (repo / "tools/playground/site").mkdir(parents=True)

            # Minimal real playground build.py + sql.js in temp repo.
            shutil.copy2(REPO_ROOT / "tools/playground/build.py", repo / "tools/playground/build.py")
            (repo / "tools/playground/site/sql.js").write_text(
                'const ref = apiLink("CslibFrontier/Languages/SQL/JoinSize", "joinSize");\n',
                encoding="utf-8",
            )

            (repo / "CslibFrontier/Languages/SQL/JoinSize.lean").write_text(
                "namespace Cslib.SQL\n"
                "/-- Exact bag equijoin cardinality. -/\n"
                "theorem joinSize_eq (n : Nat) : n = n := rfl\n"
                "theorem joinSize_null_counterexample : True := trivial\n"
                "end Cslib.SQL\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier/Crypto/Protocols/OPRF/Spec.lean").write_text(
                "namespace Cslib.Crypto.OPRF\n"
                "/-- Honest OPRF correctness. -/\n"
                "theorem oprf_correct (n : Nat) : n = n := rfl\n"
                "end Cslib.Crypto.OPRF\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier/Crypto/Protocols/OPRF/DomainSepNecessity.lean").write_text(
                "import CslibFrontier.Crypto.Protocols.OPRF.Spec\n"
                "namespace Cslib.Crypto.OPRF\n"
                "theorem oprf_omitted_dst_counterexample : True := trivial\n"
                "end Cslib.Crypto.OPRF\n",
                encoding="utf-8",
            )
            (repo / "results/libkin-2004.md").write_text(
                "# Libkin Audit\n\n"
                "## Chapter 1: SQL\n\n"
                "| Item | Kind | Status | Formalized as / Notes |\n"
                "|------|------|--------|-----------------------|\n"
                "| **Theorem 1.1** — Join size | Theorem | Covered | `joinSize_eq` |\n",
                encoding="utf-8",
            )
            (repo / "results/standards-ietf-cfrg.md").write_text(
                "# IETF / IRTF-CFRG\n\n"
                "| Standard & Pinned Spec | Primitive & Coverage | Formalized Modules & Key Declarations | Test Vectors / Witnesses | Security Game & Reduction | Hardness Assumptions | Badges |\n"
                "|---|---|---|---|---|---|---|\n"
                "| **RFC 9497** — OPRF (https://www.rfc-editor.org/rfc/rfc9497) | OPRF · Spec | [Spec.lean](../CslibFrontier/Crypto/Protocols/OPRF/Spec.lean) (`oprf_correct`) | — | Honest correctness | — | Spec & Wire |\n",
                encoding="utf-8",
            )

            lib_paths = sorted(
                p.relative_to(repo).as_posix()
                for p in (repo / "CslibFrontier").rglob("*.lean")
            )
            lib = rm.LibraryIndex(repo, lib_paths)
            ctx = {"lib": lib, "assumptions": []}

            # Textbooks payload
            book = next(b for b in audits.BOOKS if b.key == "libkin")
            rows, ch_titles = audits.load_book(repo, book)

            class _FakeH:
                def __init__(self, r: Path):
                    self.repo = r

            tb = sd.textbooks(
                _FakeH(repo),
                {"libkin": rows},
                {"results": []},
                {},
                {"libkin": ch_titles},
                ctx=ctx,
            )
            self.assertEqual(
                tb["decl_links"]["joinSize_eq"],
                ["CslibFrontier.Languages.SQL.JoinSize", "Cslib.SQL.joinSize_eq"],
            )
            sig_key = "CslibFrontier.Languages.SQL.JoinSize:Cslib.SQL.joinSize_eq"
            self.assertIn(sig_key, tb["decl_sigs"])
            self.assertIn("theorem joinSize_eq (n : Nat) : n = n", tb["decl_sigs"][sig_key][1])
            self.assertEqual(tb["playgrounds"]["Languages.SQL.JoinSize"], ["sql", "3-Valued Bag SQL"])
            self.assertEqual(
                tb["counterexamples"]["Languages.SQL.JoinSize"][0][:2],
                ["Cslib.SQL.joinSize_null_counterexample", "Languages.SQL.JoinSize"],
            )

            # Standards payload
            sp = standards.build_payload(repo, results_payload={"results": []}, ctx=ctx)
            std = sp["standards"][0]
            # Existing 4-tuple decl contract preserved.
            self.assertEqual(
                std["decls"],
                [["oprf_correct", "CslibFrontier.Crypto.Protocols.OPRF.Spec",
                  "Cslib.Crypto.OPRF.oprf_correct", 3]],
            )
            std_sig_key = "CslibFrontier.Crypto.Protocols.OPRF.Spec:Cslib.Crypto.OPRF.oprf_correct"
            self.assertIn(std_sig_key, sp["decl_sigs"])
            self.assertIn("theorem oprf_correct (n : Nat) : n = n", sp["decl_sigs"][std_sig_key][1])
            self.assertEqual(sp["decl_sigs"][std_sig_key][2], "Honest OPRF correctness.")
            self.assertEqual(
                std["counterexamples"][0][:2],
                ["Cslib.Crypto.OPRF.oprf_omitted_dst_counterexample",
                 "Crypto.Protocols.OPRF.DomainSepNecessity"],
            )

    def test_frontend_js_contracts_and_optional_node_syntax(self):
        tb_js = (VIZ_DIR / "site" / "textbooks.js").read_text(encoding="utf-8")
        std_js = (VIZ_DIR / "site" / "standards.js").read_text(encoding="utf-8")

        for name, js in (("textbooks.js", tb_js), ("standards.js", std_js)):
            self.assertIn("highlightLean", js, f"{name} must use V.highlightLean")
            self.assertIn("modules.html#m=", js, f"{name} must link to Module Explorer")
            self.assertIn('replace(/^CslibFrontier\\./, "")', js, f"{name} must strip CslibFrontier. prefix")
            self.assertIn("playground/#lab=", js, f"{name} must support verified playground deep links")
            self.assertIn("ed-copy-btn", js, f"{name} must provide copyable #check / #print axioms")

        node = shutil.which("node")
        if node:
            for js_name in ("textbooks.js", "standards.js"):
                res = subprocess.run(
                    [node, "--check", str(VIZ_DIR / "site" / js_name)],
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(res.returncode, 0, f"node --check failed on {js_name}: {res.stderr}")


if __name__ == "__main__":
    unittest.main()
