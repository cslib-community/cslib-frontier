# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Fast stdlib-only unit tests for `scripts/check_site_browser.py` (no browser required)."""
from __future__ import annotations

from contextlib import redirect_stderr
import gc
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_site_browser as csb  # noqa: E402


class GeometryTests(unittest.TestCase):
    """Tests for bounding-box overlap, text row overlap, fixed chrome, and path clearance."""

    def test_find_overlapping_pairs(self) -> None:
        a = csb.Box(0, 0, 50, 20, label="A")
        touch = csb.Box(50, 0, 50, 20, label="Touch")
        graze = csb.Box(49.7, 0, 50, 20, label="Graze")
        hit = csb.Box(40, 10, 50, 20, label="Hit")
        self.assertEqual(csb.find_overlapping_pairs([a, touch], tol=0.5), [])
        self.assertEqual(csb.find_overlapping_pairs([a, graze], tol=0.5), [])
        pairs = csb.find_overlapping_pairs([a, touch, hit])
        self.assertEqual(len(pairs), 2)
        self.assertEqual((pairs[0][0].label, pairs[0][1].label), ("A", "Hit"))
        self.assertEqual((pairs[0][2], pairs[0][3]), (10.0, 10.0))

    def test_same_row_text_overlap_distinguishes_stacked_lines(self) -> None:
        title = csb.Box(10, 10, 180, 12, label="One-way functions…")
        count_hit = csb.Box(178, 10, 18, 12, label="27")
        count_ok = csb.Box(200, 10, 18, 12, label="27")
        subtitle = csb.Box(40, 24, 120, 11, label="12 mods · 40 thms")
        self.assertTrue(csb.same_row_text_overlap(title, count_hit))
        self.assertFalse(csb.same_row_text_overlap(title, count_ok))
        self.assertFalse(csb.same_row_text_overlap(title, subtitle))
        self.assertFalse(csb.same_row_text_overlap(title, csb.Box(20, 10, 10, 0)))

    def test_fixed_covers_main(self) -> None:
        main = csb.Box(40, 60, 1000, 900, label="main")
        topbar = csb.Box(0, 0, 1440, 36, label="div#csf-topbar")
        header = csb.Box(0, 36, 1440, 51, label="header")
        tiny = csb.Box(0, 100, 56, 400, label="nav.edge")  # 16px overlap with main
        sidebar = csb.Box(10, 104, 270, 850, label="nav.nav")
        crossnav = csb.Box(52, 0, 790, 896, label="nav.zoo-crossnav")
        self.assertIsNone(csb.fixed_covers_main(topbar, main))
        self.assertIsNone(csb.fixed_covers_main(header, main))
        self.assertIsNone(csb.fixed_covers_main(tiny, main))
        self.assertEqual(csb.fixed_covers_main(sidebar, main), (240.0, 850.0))
        self.assertEqual(csb.fixed_covers_main(crossnav, main), (790.0, 836.0))

    def test_path_clearance_catches_crossing_and_oob(self) -> None:
        vb = csb.Box(0, 0, 200, 200)
        nodes = [
            csb.Box(80, 150, 40, 20, label="P", ids=("P",)),
            csb.Box(80, 90, 40, 20, label="ZPP", ids=("ZPP",)),
            csb.Box(80, 30, 40, 20, label="EXP", ids=("EXP",)),
        ]
        clean = [(80.0, 160.0), (20.0, 160.0), (20.0, 100.0), (20.0, 40.0), (80.0, 40.0)]
        self.assertEqual(csb.check_path_clearance(clean, vb, nodes, {"P", "EXP"}), [])

        crossing = [(100.0, 150.0), (100.0, 100.0), (100.0, 50.0)]
        issues = csb.check_path_clearance(crossing, vb, nodes, {"P", "EXP"})
        self.assertEqual(len(issues), 1)
        self.assertIn("ZPP", issues[0])

        oob = [(80.0, 160.0), (-10.0, 160.0), (-10.0, 40.0), (80.0, 40.0)]
        oob_issues = csb.check_path_clearance(oob, vb, nodes, {"P", "EXP"})
        self.assertEqual(len(oob_issues), 1)
        self.assertIn("leaves viewBox", oob_issues[0])


class OfflineStripAndReportTests(unittest.TestCase):
    """Tests for CDN stripping, Chrome probe round-tripping, evaluation, and formatting."""

    def test_strip_external_css_and_html_refs(self) -> None:
        css = (
            "@import url('https://cdnjs.cloudflare.com/ajax/libs/lato/lato.css');\n"
            '@import "http://example.com/font.css" screen;\n'
            "@import url('./local.css');\n"
            "body { color: black; }\n"
        )
        stripped = csb.strip_external_css_imports(css)
        self.assertNotIn("cdnjs", stripped)
        self.assertNotIn("example.com", stripped)
        self.assertIn("@import url('./local.css');", stripped)
        self.assertIn("body { color: black; }", stripped)

        doc = (
            '<html><head><link rel="stylesheet" href="https://cdn.example/a.css"/>'
            '<link rel="stylesheet" href="../style.css"/>'
            "<style>@import url('https://cdn.example/b.css'); p{margin:0}</style>"
            '</head><body><a href="https://github.com/example">repo</a></body></html>'
        )
        cleaned = csb.strip_external_html_refs(doc)
        self.assertNotIn("cdn.example", cleaned)
        self.assertIn('../style.css', cleaned)
        self.assertIn("p{margin:0}", cleaned)
        self.assertIn("https://github.com/example", cleaned)

    def test_inject_and_extract_report(self) -> None:
        injected = csb.inject_chrome_audit(
            "<html><head><title>T</title></head><body>"
            "<script>const s = '</body>';</script><main>hi</main></body></html>",
            ["#lede"],
        )
        self.assertIn("__csfSmokeErrors", injected)
        self.assertIn(csb.REPORT_SCRIPT_ID, injected)
        self.assertLess(injected.index("<main>hi</main>"), injected.index(csb.REPORT_SCRIPT_ID))

        dom = (
            f'<html><body><script id="{csb.REPORT_SCRIPT_ID}" type="application/json">'
            '{"errors":[],"note":"a\\u003cb"}'
            "</script></body></html>"
        )
        self.assertEqual(csb.extract_chrome_report(dom), {"errors": [], "note": "a<b"})
        with self.assertRaises(RuntimeError):
            csb.extract_chrome_report("<html><body></body></html>")

    def test_strip_and_extract_edge_cases(self) -> None:
        # Unclosed quote / missing semicolon before a valid @import; unquoted url(); local preserved.
        css = (
            "@import url('https://cdn.example/unclosed\n"
            "@IMPORT url(http://cdn.example/a;b) screen;\n"
            "@import url('https://cdn.example/c.css' );\n"
            "@import url('./keep.css');\n"
            "@import 'https://cdn.example/no-semicolon'"
        )
        stripped = csb.strip_external_css_imports(css)
        self.assertIn("@import url('./keep.css');", stripped)
        self.assertIn("@import 'https://cdn.example/no-semicolon'", stripped)
        self.assertNotIn("a;b", stripped)
        self.assertNotIn("c.css", stripped)

        # Link rel/href ordering, unquoted rel, non-stylesheet preserved, <linkrel> ignored,
        # multiple <style> blocks and unclosed trailing <style>.
        doc = (
            '<LINK HREF="https://cdn.example/a.css" REL=preload>'
            '<link rel="icon" href="https://cdn.example/icon.png">'
            '<linkrel="stylesheet" href="https://cdn.example/not-a-link.css">'
            '<STYLE type="text/css">@import "https://cdn.example/s1.css"; a{color:red}</STYLE>'
            '<style>@import url(./ok.css); b{color:blue}</style>'
            '<style unclosed'
        )
        cleaned = csb.strip_external_html_refs(doc)
        self.assertNotIn("a.css", cleaned)
        self.assertNotIn("s1.css", cleaned)
        self.assertIn("icon.png", cleaned)
        self.assertIn("not-a-link.css", cleaned)
        self.assertIn("a{color:red}", cleaned)
        self.assertIn("@import url(./ok.css);", cleaned)
        self.assertTrue(cleaned.endswith("<style unclosed"))

        # <header> is not treated as <head>; unclosed <head prepends trap; uppercase <HEAD> works.
        no_head = csb.inject_chrome_audit("<header>top</header><main>m</main>", [])
        self.assertTrue(no_head.startswith("<script>"))
        unclosed_head = csb.inject_chrome_audit("<head attr='1' no closing bracket", [])
        self.assertTrue(unclosed_head.startswith("<script>"))
        upper_head = csb.inject_chrome_audit("<HEAD lang='en'><title>x</title></HEAD><body></body>", [])
        self.assertIn("<HEAD lang='en'><script>", upper_head)

        # Report extraction skips unrelated <script> tags and rejects unclosed report tags.
        dom = (
            '<script id="other">{"bad":1}</script>'
            f'<SCRIPT type="application/json" ID="{csb.REPORT_SCRIPT_ID}">{{"ok":true}}</SCRIPT>'
        )
        self.assertEqual(csb.extract_chrome_report(dom), {"ok": True})
        with self.assertRaises(RuntimeError):
            csb.extract_chrome_report(f'<script id="{csb.REPORT_SCRIPT_ID}">{{"ok":true}}')

    def test_html_and_css_scanners_stay_linear_on_adversarial_inputs(self) -> None:
        rid = csb.REPORT_SCRIPT_ID

        def measure_ms(fn, payload: str, repeats: int = 5) -> float:
            fn(payload)
            gc.collect()
            best = float("inf")
            for _ in range(repeats):
                t0 = time.process_time()
                fn(payload)
                dt = (time.process_time() - t0) * 1000.0
                if dt < best:
                    best = dt
            return best

        cases = (
            ("css_no_semi", csb.strip_external_css_imports, lambda n: '@import "http://a" ' * (n // 19)),
            ("css_url_no_paren", csb.strip_external_css_imports, lambda n: "@import url('https://a' " * (n // 24) + ";"),
            ("style_unclosed_tag", csb.strip_external_html_refs, lambda n: "<style " * (n // 7)),
            ("style_unclosed_block", csb.strip_external_html_refs, lambda n: "<style>" * (n // 7)),
            ("link_unclosed", csb.strip_external_html_refs, lambda n: "<link " * (n // 6)),
            ("link_rel_only", csb.strip_external_html_refs, lambda n: "<link rel=stylesheet " * (n // 21) + ">"),
            ("head_unclosed", lambda s: csb.inject_chrome_audit(s, []), lambda n: "<head " * (n // 6)),
            ("report_unclosed_tag", csb._extract_report_payload, lambda n: "<script " * (n // 8)),
            ("report_unclosed_block", csb._extract_report_payload, lambda n: f'<script id="{rid}">' * (n // 32)),
            ("report_repeated_id", csb._extract_report_payload, lambda n: "<script " + f'id="{rid}" ' * (n // 24)),
        )
        for name, fn, make_payload in cases:
            with self.subTest(case=name):
                t16 = measure_ms(fn, make_payload(16384))
                t64 = measure_ms(fn, make_payload(65536))
                self.assertLess(t16, 150.0)
                self.assertLess(t64, 600.0)
                self.assertLess(t64 / max(t16, 0.2), 9.0)

    def test_evaluate_snapshot_and_deterministic_formatting(self) -> None:
        spec = csb.PageSpec("viz/index.html", "charts", required_non_empty=("#lede", "#digest"))
        clean_snap = {
            "errors": [],
            "scrollWidth": 1442,
            "clientWidth": 1440,
            "main": {"x": 20, "y": 40, "w": 1400, "h": 800},
            "fixed": [{"label": "div#csf-topbar", "x": 0, "y": 0, "w": 1440, "h": 36}],
            "required": {
                "#lede": {"present": True, "length": 42},
                "#digest": {"present": True, "length": 100},
            },
            "svgs": [
                {
                    "id": "#chart",
                    "viewBox": {"x": 0, "y": 0, "w": 200, "h": 100},
                    "texts": [{"x": -1.5, "y": 10, "w": 40, "h": 12, "text": "ok"}],
                    "nodeGroups": {"h-node": [], "g-node": []},
                    "sepPaths": [],
                    "pillTextGroups": [],
                }
            ],
        }
        self.assertEqual(csb.evaluate_snapshot(spec, (1440, 1100), clean_snap), [])
        pass_msg = csb.format_report(
            [], audited_pages=1, viewports=[(1440, 1100)], backend="chrome", site=Path("/site")
        )
        self.assertTrue(pass_msg.startswith("PASS site-smoke (chrome):"))
        self.assertIn("0 violations", pass_msg)

        bad_snap = {
            "errors": ["error: boom"],
            "scrollWidth": 1500,
            "clientWidth": 1440,
            "main": {"x": 20, "y": 40, "w": 1400, "h": 800},
            "fixed": [{"label": "nav.zoo-crossnav", "x": 40, "y": 0, "w": 400, "h": 700}],
            "required": {
                "#lede": {"present": True, "length": 0},
                "#digest": {"present": False, "length": 0},
            },
            "svgs": [
                {
                    "id": "#s",
                    "viewBox": {"x": 0, "y": 0, "w": 200, "h": 100},
                    "texts": [{"x": -8, "y": 10, "w": 20, "h": 10, "text": "C1"}],
                    "nodeGroups": {
                        "h-node": [
                            {"x": 10, "y": 10, "w": 40, "h": 20, "label": "N1", "ids": ["N1"]},
                            {"x": 30, "y": 15, "w": 40, "h": 20, "label": "N2", "ids": ["N2"]},
                        ],
                        "g-node": [],
                    },
                    "sepPaths": [
                        {
                            "d": "M0,0 A10,10 0 0 1 20,0",
                            "label": "A -> B",
                            "ids": ["A", "B"],
                            "samples": [[15, 20]],
                        },
                        {
                            "d": "M0,0 L10,0",
                            "label": "empty-samples",
                            "ids": [],
                            "samples": [],
                        },
                    ],
                    "pillTextGroups": [
                        {
                            "label": "pill",
                            "texts": [
                                {"x": 10, "y": 10, "w": 90, "h": 12, "text": "Long label"},
                                {"x": 92, "y": 10, "w": 20, "h": 12, "text": "27"},
                            ],
                        }
                    ],
                }
            ],
        }
        findings = csb.evaluate_snapshot(spec, (1440, 1100), bad_snap)
        checks = {f.check for f in findings}
        self.assertEqual(
            checks,
            {
                "js-error",
                "fixed-overlay",
                "horizontal-overflow",
                "svg-text-clip",
                "svg-node-overlap",
                "svg-sep-path",
                "svg-text-overlap",
                "empty-content",
                "missing-content",
            },
        )
        self.assertIn(
            "no path samples returned",
            "\n".join(f.detail for f in findings if f.check == "svg-sep-path"),
        )
        rep_a = csb.format_report(
            findings, audited_pages=1, viewports=[(1440, 1100)], backend="playwright", site=Path("/s")
        )
        rep_b = csb.format_report(
            list(reversed(findings)),
            audited_pages=1,
            viewports=[(1440, 1100)],
            backend="playwright",
            site=Path("/s"),
        )
        self.assertEqual(rep_a, rep_b)
        self.assertIn(f"{len(findings)} violation(s):", rep_a)

    def test_merge_page_errors_deduplicates(self) -> None:
        snap = {"errors": ["error: ReferenceError: x is not defined (app.js:1)"]}
        csb._merge_page_errors(
            snap,
            [
                "pageerror: ReferenceError: x is not defined",
                "pageerror: TypeError: other",
            ],
        )
        self.assertEqual(len(snap["errors"]), 2)
        self.assertEqual(snap["errors"][1], "pageerror: TypeError: other")


class CliAndSyntaxTests(unittest.TestCase):
    """Tests for CLI error handling, page discovery, and JS syntax."""

    def test_missing_site_dir_returns_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "does-not-exist"
            err = io.StringIO()
            with redirect_stderr(err):
                rc = csb.main(["--site", str(missing)])
            self.assertNotEqual(rc, 0)
            self.assertIn("does not exist", err.getvalue())

    def test_empty_site_dir_returns_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            err = io.StringIO()
            with redirect_stderr(err):
                rc = csb.main(["--site", tmp])
            self.assertNotEqual(rc, 0)
            self.assertIn("no auditable pages", err.getvalue())

    def test_discover_pages_and_viewport_parsing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "index.html").write_text("<html></html>", encoding="utf-8")
            (root / "playground").mkdir()
            (root / "playground/index.html").write_text("<html></html>", encoding="utf-8")
            found = csb.discover_pages(root)
            self.assertEqual(
                [p.label for p in found],
                [
                    "index.html",
                    "playground/index.html",
                    "playground/index.html#lab=reductions",
                    "playground/index.html#lab=sat",
                    "playground/index.html#lab=streaming",
                    "playground/index.html#lab=matching",
                ],
            )
            filtered = csb.discover_pages(root, only=["playground/index.html#lab=sat"])
            self.assertEqual([p.label for p in filtered], ["playground/index.html#lab=sat"])

        self.assertEqual(csb.parse_viewport("1440x1100"), (1440, 1100))
        self.assertEqual(csb.parse_viewport("390X844"), (390, 844))
        for bad in ("1440", "0x100", "100x-5", "wide"):
            with self.assertRaises(ValueError):
                csb.parse_viewport(bad)

    def test_js_probe_syntax(self) -> None:
        node = shutil.which("node")
        gjs = shutil.which("gjs")
        if not node and not gjs:
            self.skipTest("neither node nor gjs is installed")
        js_source = (
            csb.ERROR_TRAP_JS
            + "\nconst __csfAuditProbe = ("
            + csb.AUDIT_PROBE_JS
            + ");\n"
        )
        with tempfile.NamedTemporaryFile("w", suffix=".js", encoding="utf-8", delete=True) as tf:
            tf.write(js_source)
            tf.flush()
            if node:
                proc = subprocess.run([node, "--check", tf.name], capture_output=True, text=True)
                self.assertEqual(proc.returncode, 0, msg=proc.stderr)
            if gjs:
                path_js = json.dumps(tf.name)
                check_expr = (
                    f"const [ok, bytes] = imports.gi.GLib.file_get_contents({path_js}); "
                    "if (!ok) throw new Error('read failed'); "
                    "new Function(new TextDecoder().decode(bytes));"
                )
                proc = subprocess.run([gjs, "-c", check_expr], capture_output=True, text=True)
                self.assertEqual(proc.returncode, 0, msg=proc.stderr)


if __name__ == "__main__":
    unittest.main()
