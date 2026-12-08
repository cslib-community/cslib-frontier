# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Regression tests for `tools/maps/pages.py` browser-JSON safety."""

from __future__ import annotations

import json
import re
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import pages  # noqa: E402


def _minimal_payloads() -> tuple[dict, dict, dict, dict, dict, dict, dict]:
    meta = {"commit": "abc123", "hasIndex": False}
    red = {"stats": {"problems": 0}, "problems": [], "encodings": []}
    cry = {"stats": {"assumptions": 0}, "flagships": [], "assumptions": []}
    alg = {"stats": {"entries": 0}, "entries": []}
    mod = {"stats": {"models": 0}, "models": []}
    bp = {"stats": {"landmarks": 0}, "landmarks": [], "programs": []}
    err = {"stats": {"total": 0}, "entries": []}
    return meta, red, cry, alg, mod, bp, err


class MapsPagesJsonTests(unittest.TestCase):
    def test_safe_json_rejects_nonfinite_floats(self) -> None:
        for bad in (
            float("nan"),
            float("inf"),
            float("-inf"),
            {"a": [1, float("nan")]},
            {"nested": {"b": float("inf")}},
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                pages._safe_json(bad)

    def test_safe_json_preserves_unicode_and_escapes_lt(self) -> None:
        payload = {"label": "NP ⊆ PSPACE", "script": "</script><!-- <script>", "val": 1.5}
        encoded = pages._safe_json(payload)
        self.assertNotIn("<", encoded)
        self.assertIn("⊆", encoded)
        self.assertEqual(json.loads(encoded), payload)

    def test_write_site_rejects_nonfinite_payload_and_emits_strict_json(self) -> None:
        meta, red, cry, alg, mod, bp, err = _minimal_payloads()
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "ok"
            written = pages.write_site(out, meta, red, cry, alg, mod, bp, err)
            self.assertGreater(len(written), 0)

            def _reject_nan(tok: str) -> None:
                raise ValueError(f"invalid JSON constant: {tok}")

            for p in written:
                if p.suffix == ".html":
                    m = re.search(r'<script id="data" type="application/json">(.*?)</script>',
                                  p.read_text(encoding="utf-8"), re.S)
                    self.assertIsNotNone(m, p.name)
                    json.loads(m.group(1), parse_constant=_reject_nan)
                elif p.suffix == ".json":
                    json.loads(p.read_text(encoding="utf-8"), parse_constant=_reject_nan)

            bad_red = {**red, "stats": {"score": float("nan")}}
            with self.assertRaises(ValueError):
                pages.write_site(Path(tmp) / "bad", meta, bad_red, cry, alg, mod, bp, err)


if __name__ == "__main__":
    unittest.main()
