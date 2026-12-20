# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and integration tests for the 6-metric Quality Observatory (`tools/viz/quality.py`)."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import quality  # noqa: E402
import site_data as sd  # noqa: E402


def _git(repo: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repo), *args],
        text=True,
        stderr=subprocess.DEVNULL,
    ).strip()


def _init_repo(tmp: Path) -> Path:
    _git(tmp, "init", "-b", "main")
    _git(tmp, "config", "user.name", "Test User")
    _git(tmp, "config", "user.email", "test@example.com")
    return tmp


def _commit(repo: Path, msg: str, when: str = "2026-12-19T12:00:00Z") -> str:
    _git(repo, "add", "-A")
    env = {
        "GIT_AUTHOR_DATE": when,
        "GIT_COMMITTER_DATE": when,
        "PATH": subprocess.os.environ.get("PATH", ""),
        "HOME": str(repo),
    }
    subprocess.check_call(
        ["git", "-C", str(repo), "commit", "-m", msg],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        env=env,
    )
    return _git(repo, "rev-parse", "HEAD")


class ScanLeanSourceTests(unittest.TestCase):
    def test_masks_comments_and_strings_and_counts_proofs_and_idioms(self):
        src = """/-
erw unfold by_cases grind scoped grind grind_pattern
import CslibFrontier.Fake.CommentImport
-/
module
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Bits
import CslibFrontier.Probability.PMF

-- erw unfold by_cases grind
/-- Docstring mentioning erw and unfold and grind. -/
@[simp, scoped grind =]
theorem foo (x : Nat) : x = x := by
  by_cases h : x = 0
  · erw [h]
    rfl
  · unfold id
    grind

scoped grind_pattern foo => id x

lemma bar : String := by
  exact "erw unfold by_cases grind"
"""
        rec = quality.scan_lean_source("CslibFrontier/Crypto/Demo.lean", src)
        self.assertEqual(rec["area"], "Crypto")
        self.assertEqual(rec["module"], "CslibFrontier.Crypto.Demo")
        self.assertEqual(
            rec["imports"],
            ["CslibFrontier.Foundations.Data.Bits", "CslibFrontier.Probability.PMF"],
        )
        self.assertEqual(rec["proof_count"], 2)
        # foo: 5 tactic lines (+ scoped grind_pattern before next theorem header) + bar: 1 line
        self.assertEqual(rec["proof_lines"], 7)
        self.assertTrue(rec["uses_grind"])
        # `scoped grind =` contains `grind` once, plus tactic `grind` once = 2 word hits.
        self.assertEqual(rec["grind_calls"], 2)
        self.assertEqual(rec["scoped_grind"], 1)
        self.assertEqual(rec["grind_patterns"], 1)
        self.assertEqual(rec["erw"], 1)
        self.assertEqual(rec["unfold"], 1)
        self.assertEqual(rec["by_cases"], 1)

    def test_detects_long_proofs_and_monoliths(self):
        body = "\n".join(["  have h := rfl"] * 105) + "\n  trivial\n"
        src = f"module\npublic import CslibFrontier.Init\ntheorem big : True := by\n{body}"
        rec = quality.scan_lean_source("CslibFrontier/Logics/Big.lean", src)
        self.assertEqual(rec["over_60"], 1)
        self.assertEqual(rec["over_100"], 1)
        self.assertEqual(rec["over_200"], 0)
        self.assertEqual(len(rec["long_rows"]), 1)
        self.assertEqual(rec["long_rows"][0]["name"], "big")
        self.assertEqual(rec["long_rows"][0]["lines"], 106)


class TopologyTests(unittest.TestCase):
    def test_diamond_fan_in_reach_and_leaf_ratio(self):
        # A <- B, A <- C, B <- D, C <- D, D <- E, F isolated
        def mk(mod, imps):
            return {
                "module": mod,
                "path": mod.replace(".", "/") + ".lean",
                "area": mod.split(".")[1],
                "imports": imps,
                "lines": 100,
                "code": 80,
            }

        recs = [
            mk("CslibFrontier.Foundations.A", []),
            mk("CslibFrontier.Foundations.B", ["CslibFrontier.Foundations.A"]),
            mk("CslibFrontier.Foundations.C", ["CslibFrontier.Foundations.A"]),
            mk("CslibFrontier.Algorithms.D", ["CslibFrontier.Foundations.B", "CslibFrontier.Foundations.C"]),
            mk("CslibFrontier.Algorithms.E", ["CslibFrontier.Algorithms.D"]),
            mk("CslibFrontier.Privacy.F", []),
        ]
        topo = quality.compute_topology(recs)
        self.assertEqual(topo["total_modules"], 6)
        # Zero direct importers: E and F -> 2
        self.assertEqual(topo["zero_importer_count"], 2)
        # <= 1 direct importer: B(1), C(1), D(1), E(0), F(0) -> 5; A has 2 direct importers
        self.assertEqual(topo["leaf_count"], 5)
        self.assertEqual(topo["max_fan_in"], 2)
        top0 = topo["top_hubs"][0]
        self.assertEqual(top0["module"], "CslibFrontier.Foundations.A")
        self.assertEqual(top0["fan_in"], 2)
        # Transitive reach of A is {B, C, D, E} = 4 (diamond deduplicated!)
        self.assertEqual(top0["reach"], 4)


class AllowlistAndToolingTests(unittest.TestCase):
    def test_counts_allowlists_baselines_and_scripts(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "scripts").mkdir()
            (root / "tools").mkdir()
            (root / "scripts/heartbeat_allowlist.txt").write_text("# comment\n\nFoo.lean\n")
            (root / "scripts/rec_depth_allowlist.txt").write_text("# empty\n")
            (root / "scripts/tidy_allowlist.txt").write_text("A.lean\nB.lean\n")
            (root / "scripts/dead_code_baseline.json").write_text("{}\n")
            (root / "scripts/projection_chains_baseline.json").write_text("{}\n")
            (root / "scripts/encoding_readability_baseline.json").write_text("{}\n")
            (root / "scripts/tidy_surface_baseline.json").write_text("{}\n")
            (root / "scripts/hardness_assumptions_baseline.json").write_text(
                json.dumps({"docstrings": ["a"], "locators": [], "headlines": []})
            )
            (root / "scripts/reduction_witnesses_baseline.json").write_text(
                json.dumps({
                    "r1": {"kind": "via_certified_program"},
                    "r2": {"kind": "exempt"},
                    "r3": {"kind": "gap"},
                })
            )
            (root / "scripts/security_premises_baseline.json").write_text(
                json.dumps({"s1": {"why": "x"}, "s2": {"why": "y"}})
            )
            (root / "scripts/check_foo.py").write_text("print(1)\nprint(2)\n")
            (root / "scripts/test_check_foo.py").write_text("assert True\n")
            (root / "scripts/run.sh").write_text("#!/bin/sh\necho ok\n")
            (root / "tools/helper.py").write_text("# tool\n")

            res = quality.compute_allowlists_and_tooling(root, ref=None)
            self.assertEqual(res["allowlist_total"], 3)
            # Gaps: hardness(1) + reduction_witnesses gap(1) + security_premises(2) = 4
            self.assertEqual(res["baseline_gaps_total"], 4)
            rw = next(b for b in res["baselines"] if b["key"] == "reduction_witnesses")
            self.assertEqual(rw["entries"], 3)
            self.assertEqual(rw["gaps"], 1)
            self.assertEqual(res["scripts"]["python_files"], 2)
            self.assertEqual(res["scripts"]["python_non_test"], 1)
            self.assertEqual(res["scripts"]["python_tests"], 1)
            self.assertEqual(res["scripts"]["shell_files"], 1)
            self.assertEqual(res["tools"]["total_files"], 1)


class CampaignLedgerAndObservatoryTests(unittest.TestCase):
    def test_campaign_ledger_replay_and_full_observatory(self):
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            lib = repo / "CslibFrontier" / "Logics"
            lib.mkdir(parents=True)
            (repo / "scripts").mkdir()
            (repo / "scripts/heartbeat_allowlist.txt").write_text("# empty\n")

            # Baseline commit: 10-line proof
            long_body = "\n".join(["  have h := rfl"] * 9) + "\n  trivial\n"
            (lib / "Demo.lean").write_text(
                f"module\npublic import CslibFrontier.Init\ntheorem t : True := by\n{long_body}"
            )
            base_sha = _commit(repo, "feat(Logics): initial baseline", "2026-12-19T10:00:00Z")

            # Non-refactor feat commit: adds a 5-line proof
            (lib / "Extra.lean").write_text(
                "module\npublic import CslibFrontier.Init\n"
                "theorem u : True := by\n  have a := rfl\n  have b := rfl\n  have c := rfl\n  have d := rfl\n  trivial\n"
            )
            _commit(repo, "feat(Logics): add Extra (#101)", "2026-12-19T12:00:00Z")

            # Refactor commit tagged #18835: shrinks Demo from 10 proof lines to 1 proof line (-9)
            (lib / "Demo.lean").write_text(
                "module\npublic import CslibFrontier.Init\ntheorem t : True := by\n  grind\n"
            )
            _commit(repo, "refactor(Logics): compress Demo (#18835) (#102)", "2026-12-20T01:00:00Z")

            # Monolith file >= 1500 lines
            mono_lines = ["module", "public import CslibFrontier.Init", "def m : Nat := 0"]
            mono_lines.extend(f"-- pad {i}" for i in range(1520))
            (lib / "Mono.lean").write_text("\n".join(mono_lines) + "\n")
            _commit(repo, "feat(Logics): add Mono (#103)", "2026-12-20T02:00:00Z")

            camp = quality.compute_campaign_18835(
                repo, ref="HEAD", current_proof_lines=6,
                baseline_sha=base_sha, baseline_proof_lines=10, max_workers=1,
            )
            self.assertTrue(camp["available"])
            self.assertEqual(camp["refactor_commits"], 1)
            self.assertEqual(camp["refactor_net_saved"], 9)
            self.assertEqual(camp["campaign_tagged_commits"], 1)
            self.assertEqual(camp["campaign_tagged_saved"], 9)
            self.assertEqual(camp["top_saves"][0]["pr"], 102)
            self.assertEqual(camp["top_saves"][0]["saved"], 9)

            # Full observatory payload + summary + search index entry
            obs = quality.build_quality_observatory(repo, ref="HEAD", max_workers=1)
            self.assertEqual(obs["totals"]["modules"], 3)
            self.assertEqual(obs["proof_health"]["total_proofs"], 2)
            self.assertEqual(obs["proof_health"]["total_proof_lines"], 6)
            self.assertEqual(obs["monoliths"]["ge_1500_count"], 1)
            self.assertEqual(obs["monoliths"]["ge_2000_count"], 0)
            self.assertFalse(obs["campaign_18835"]["available"])  # 913c03fc6f absent in synthetic repo
            summary = quality.format_summary(obs)
            self.assertIn("Quality Observatory snapshot", summary)
            self.assertIn("Monoliths: 1 ≥1,500L", summary)

            sidx = sd.search_index(
                {"prs": False, "agents": False},
                {"fields": ["name", "area", "subarea", "code", "theorems"], "rows": [], "total": 3},
                {"results": []},
                [],
                [],
                quality_payload=obs,
            )
            urls = {item["url"] for item in sidx}
            self.assertIn("viz/quality.html", urls)

    def test_quality_js_asset_is_valid_and_wired(self):
        import re

        js_path = HERE / "site" / "quality.js"
        self.assertTrue(js_path.exists())
        text = js_path.read_text(encoding="utf-8")
        pages_text = (HERE / "pages.py").read_text(encoding="utf-8")
        viz_js = (HERE / "site" / "viz.js").read_text(encoding="utf-8")
        self.assertIn('V.header("Quality")', text)
        self.assertIn('["quality.html", "Quality"]', viz_js)

        # Every DOM ID queried by quality.js exists in pages.py or quality.js.
        for dom_id in re.findall(r'getElementById\("([^"]+)"\)', text):
            self.assertTrue(
                f'id="{dom_id}"' in pages_text or f'id="{dom_id}"' in text,
                f"Missing DOM id #{dom_id}",
            )
        # Every V.* helper referenced by quality.js is exported by viz.js.
        ret_block = viz_js[viz_js.rfind("return {"):]
        m = re.search(r"const \{([^}]+)\} = V;", text)
        self.assertIsNotNone(m)
        props = [p.strip() for p in m.group(1).split(",")]
        props.extend(re.findall(r"\bV\.([A-Za-z_][A-Za-z0-9_]*)", text))
        for prop in set(props):
            self.assertRegex(ret_block, rf"\b{re.escape(prop)}\b", f"V.{prop} not exported")


if __name__ == "__main__":
    unittest.main()
