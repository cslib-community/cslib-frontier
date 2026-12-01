#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Headless-browser layout and SVG smoke checker for the assembled cslib-frontier site.

Usage:
  python3 scripts/check_site_browser.py --site DIR [--backend auto|playwright|chrome]
  python3 scripts/check_site_browser.py --build-fixture DIR [--repo REPO]

Supports an optional Playwright Python backend (served over ``http://127.0.0.1`` with external
``http(s)://`` requests aborted) and a stdlib-only Chrome/Chromium CLI backend (``--dump-dom`` over
a temporary offline copy with external CDN ``@import`` directives stripped). Both backends run the
same JavaScript DOM/SVG probe and pass its snapshot to the same Python verification checks.
"""
from __future__ import annotations

import argparse
from collections.abc import Sequence
from dataclasses import dataclass
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
from urllib.parse import quote, urlsplit

SCRIPTS_DIR = Path(__file__).resolve().parent
DEFAULT_REPO = SCRIPTS_DIR.parent
FIXTURE_SHA = "0000000000000000000000000000000000000000"

DEFAULT_VIEWPORTS: tuple[tuple[int, int], ...] = (
    (1440, 1100),
    (800, 1000),
    (390, 844),
)

SYNTHETIC_ZOO_THEOREMS: tuple[str, ...] = (
    "P_subset_NP",
    "NC_subset_AC",
    "NC_mono",
    "AC_subset_NC_succ",
    "NC_subset_PPoly",
    "AC_subset_PPoly",
    "L_ssubset_PSPACE",
    "NL_ssubset_PSPACE",
    "P_ssubset_EXP",
    "NP_ssubset_NEXP",
    "PSPACE_ssubset_EXPSPACE",
)

# Minimal doc-gen4 style.css excerpt reproducing the bare `nav` / `.nav` / `header` / `main`
# layout rules (without external CDN font `@import` lines).
DOCGEN_STYLE_EXCERPT = """\
* { box-sizing: border-box; }
body {
  font-size: 17px;
  font-variant-ligatures: none;
  font-family: sans-serif;
  line-height: 1.5;
  color: var(--text-color);
  background: var(--body-bg);
}
input, select, textarea, button { font-family: inherit; }
a { color: var(--link-color); }
nav { line-height: normal; }
:root {
  --header-height: 3em;
  --fragment-offset: calc(var(--header-height) + 1em);
  --content-width: 55vw;
  --header-bg: #f8f8f8;
  --body-bg: white;
  --code-bg: #f3f3f3;
  --text-color: black;
  --link-color: hsl(210, 100%, 30%);
  --theorem-color: #8fe388;
  --axiom-and-constant-color: #f44708;
  --structure-and-inductive-color: #f0a202;
  --hamburger-bg-color: #eee;
  --hamburger-active-color: white;
  --hamburger-border-color: #ccc;
}
@supports (width: min(10px, 5vw)) {
  :root { --content-width: clamp(20em, 55vw, 60em); }
}
#nav_toggle, label[for="nav_toggle"] { display: none; }
header {
  height: var(--header-height);
  float: left;
  position: fixed;
  width: 100vw;
  max-width: 100%;
  left: 0;
  right: 0;
  top: 0;
  --header-side-padding: 1em;
  padding: 0 var(--header-side-padding);
  background: var(--header-bg);
  z-index: 1;
  display: flex;
  align-items: center;
  justify-content: space-between;
}
header > * { display: inline-block; padding: 0; margin: 0; vertical-align: middle; }
header h1 { font-weight: normal; font-size: 1.5em; }
header .header_filename { font-size: 17px; color: gray; text-align: center; line-height: 95%; }
@media screen and (max-width: 1000px) {
  :root { --content-width: 100vw; }
  .internal_nav { display: none; }
  body .nav { width: 100vw; max-width: 100vw; margin-left: 1em; z-index: 1; }
  body main { width: unset; max-width: unset; margin-left: unset; margin-right: unset; }
  #nav_toggle:not(:checked) ~ .nav { display: none; }
  #nav_toggle:checked ~ main { visibility: hidden; }
  label[for="nav_toggle"]::before { content: '\\2261'; }
  label[for="nav_toggle"] {
    display: inline-block;
    margin-right: 1em;
    border: 1px solid var(--hamburger-border-color);
    padding: 0.5ex 1ex;
    cursor: pointer;
    background: var(--hamburger-bg-color);
  }
  body header h1 { font-size: 100%; }
  header { --header-side-padding: 1ex; }
}
@media screen and (max-width: 700px) {
  header h1 span { display: none; }
  :root { --header-side-padding: 1ex; }
  #search_form button { display: none; }
  #search_form input { width: 100%; }
  body header > * { margin: 0; }
}
main, nav { margin-top: calc(var(--header-height) + 1em); }
main {
  margin-bottom: 90vh;
  max-width: var(--content-width);
  margin-left: auto;
  margin-right: auto;
}
nav {
  float: left;
  height: calc(100vh - var(--header-height) - 1em);
  position: fixed;
  top: 0;
  overflow: auto;
  --column-available-space: calc((100vw - var(--content-width) - 5em) / 2);
  --column-width: calc(var(--column-available-space) - 1ex);
  --dist-to-edge: 1ex;
  width: var(--content-width);
  max-width: var(--column-width);
}
@supports (width: min(10px, 5vw)) {
  .nav { --desired-column-width: 20em; }
  .internal_nav { --desired-column-width: 30em; }
  nav {
    --column-available-space: calc(max(0px, (100vw - var(--content-width) - 5em) / 2));
    --column-width: calc(clamp(0px, var(--column-available-space) - 1ex, var(--desired-column-width)));
    --dist-to-edge: calc(max(1ex, var(--column-available-space) - var(--column-width)));
  }
}
.nav { left: var(--dist-to-edge); }
.internal_nav { right: var(--dist-to-edge); }
.navframe { height: 100%; width: 100%; --header-height: 0; }
code, pre { background: var(--code-bg); border-radius: 5px; }
code { padding: 1px 3px; }
"""

FIXTURE_NAVBAR_HTML = (
    '<!doctype html><html lang="en"><head><meta charset="UTF-8"/>'
    '<base target="_parent"/></head><body>'
    '<h3>General documentation</h3>'
    '<div class="nav_link"><a href="./">index</a></div>'
    '</body></html>\n'
)

FIXTURE_INDEX_HTML = (
    '<!doctype html><html lang="en"><head><meta charset="UTF-8"/>'
    '<meta name="viewport" content="width=device-width, initial-scale=1"/>'
    '<link rel="stylesheet" href="./style.css"/>'
    '<link rel="icon" href="./favicon.svg"/>'
    '<title>Index</title><script>const SITE_ROOT="./";</script></head>'
    '<body><input id="nav_toggle" type="checkbox"/>'
    '<header><h1><label for="nav_toggle"></label><span>Documentation</span></h1></header>'
    '<main><a id="top"></a><h1>Documentation fixture</h1></main>'
    '<nav class="nav"><iframe src="./navbar.html" class="navframe" frameBorder="0"></iframe></nav>'
    '</body></html>\n'
)

REPORT_SCRIPT_ID = "__csf-smoke-report"

EXTERNAL_CSS_IMPORT_RE = re.compile(
    r"""@import\s+(?:url\(\s*(?:'https?://[^']*'|"https?://[^"]*"|https?://[^)\s]*)\s*\)|'https?://[^']*'|"https?://[^"]*")[^;]*;""",
    re.IGNORECASE,
)
STYLE_BLOCK_RE = re.compile(r"(<style\b[^>]*>)(.*?)(</style>)", re.IGNORECASE | re.DOTALL)
EXTERNAL_LINK_TAG_RE = re.compile(
    r"""<link\b(?=[^>]*\brel\s*=\s*["']?(?:stylesheet|preload|prefetch|preconnect|dns-prefetch)\b)(?=[^>]*\bhref\s*=\s*["']https?://)[^>]*>""",
    re.IGNORECASE,
)
HEAD_OPEN_RE = re.compile(r"<head\b[^>]*>", re.IGNORECASE)
BODY_CLOSE_RE = re.compile(r"</body\s*>", re.IGNORECASE)
REPORT_TAG_RE = re.compile(
    rf'<script\b[^>]*\bid="{REPORT_SCRIPT_ID}"[^>]*>(.*?)</script>',
    re.IGNORECASE | re.DOTALL,
)
PATH_TOKEN_RE = re.compile(
    r"[MmLlHhVvQqTtCcSsAaZz]|[-+]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][-+]?\d+)?"
)

# Installed before any page scripts so uncaught runtime errors are recorded identically in
# Playwright (`add_init_script`) and Chrome CLI (`--dump-dom`).
ERROR_TRAP_JS = """\
(function () {
  "use strict";
  if (window.__csfSmokeErrors) return;
  window.__csfSmokeErrors = [];
  window.addEventListener("error", function (ev) {
    if (!ev || (!ev.error && !ev.message)) return;
    var loc = ev.filename ? (" (" + ev.filename + ":" + (ev.lineno || 0) + ")") : "";
    var msg = ev.message || (ev.error && ev.error.message) || String(ev.error);
    window.__csfSmokeErrors.push("error: " + msg + loc);
  });
  window.addEventListener("unhandledrejection", function (ev) {
    var reason = ev ? ev.reason : "";
    var msg = reason && reason.message ? reason.message : String(reason);
    window.__csfSmokeErrors.push("unhandledrejection: " + msg);
  });
})();
"""

# Shared browser-side DOM & SVG geometry probe used verbatim by both Playwright (`page.evaluate`)
# and Chrome CLI (`--dump-dom`). Kept self-contained ES2020 with no external dependencies.
AUDIT_PROBE_JS = """\
function (opts) {
  "use strict";
  opts = opts || {};
  var requiredSelectors = Array.isArray(opts.requiredSelectors) ? opts.requiredSelectors : [];

  function round2(n) {
    return Math.round(n * 100) / 100;
  }

  function isElementVisible(el) {
    var cur = el;
    while (cur && cur.nodeType === 1) {
      if (cur.hasAttribute("hidden")) return false;
      var cs = window.getComputedStyle(cur);
      if (cs.display === "none") return false;
      if (cs.visibility === "hidden" || cs.visibility === "collapse") return false;
      var op = parseFloat(cs.opacity);
      if (!Number.isNaN(op) && op <= 0.01) return false;
      cur = cur.parentElement;
    }
    return true;
  }

  function parseViewBox(svg) {
    var raw = svg.getAttribute("viewBox");
    if (!raw) return null;
    var parts = raw.trim().split(/[\\s,]+/).map(Number);
    if (parts.length !== 4) return null;
    for (var i = 0; i < 4; i++) {
      if (!Number.isFinite(parts[i])) return null;
    }
    if (parts[2] <= 0 || parts[3] <= 0) return null;
    return { x: parts[0], y: parts[1], w: parts[2], h: parts[3] };
  }

  function bboxInSvg(el, svg) {
    var b;
    try {
      b = el.getBBox();
    } catch (_e) {
      return null;
    }
    if (!b || !Number.isFinite(b.x) || !Number.isFinite(b.y) ||
        !Number.isFinite(b.width) || !Number.isFinite(b.height)) {
      return null;
    }
    if (b.width <= 0 && b.height <= 0) return null;
    var sCtm = svg.getScreenCTM ? svg.getScreenCTM() : null;
    var eCtm = el.getScreenCTM ? el.getScreenCTM() : null;
    if (!sCtm || !eCtm) {
      return { x: round2(b.x), y: round2(b.y), w: round2(b.width), h: round2(b.height) };
    }
    var m;
    try {
      m = sCtm.inverse().multiply(eCtm);
    } catch (_e) {
      return { x: round2(b.x), y: round2(b.y), w: round2(b.width), h: round2(b.height) };
    }
    var corners = [
      [b.x, b.y],
      [b.x + b.width, b.y],
      [b.x, b.y + b.height],
      [b.x + b.width, b.y + b.height],
    ];
    var minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (var i = 0; i < corners.length; i++) {
      var cx = corners[i][0], cy = corners[i][1];
      var px = m.a * cx + m.c * cy + m.e;
      var py = m.b * cx + m.d * cy + m.f;
      if (px < minX) minX = px;
      if (py < minY) minY = py;
      if (px > maxX) maxX = px;
      if (py > maxY) maxY = py;
    }
    if (!Number.isFinite(minX) || !Number.isFinite(minY) ||
        !Number.isFinite(maxX) || !Number.isFinite(maxY)) {
      return null;
    }
    return {
      x: round2(minX),
      y: round2(minY),
      w: round2(maxX - minX),
      h: round2(maxY - minY),
    };
  }

  function samplePathFallback(pathEl, svg) {
    if (!pathEl.getTotalLength || !pathEl.getPointAtLength) return [];
    var total;
    try {
      total = pathEl.getTotalLength();
    } catch (_e) {
      return [];
    }
    if (!Number.isFinite(total) || total <= 0) return [];
    var steps = Math.max(24, Math.min(400, Math.ceil(total / 4)));
    var sCtm = svg.getScreenCTM ? svg.getScreenCTM() : null;
    var pCtm = pathEl.getScreenCTM ? pathEl.getScreenCTM() : null;
    var m = null;
    if (sCtm && pCtm) {
      try { m = sCtm.inverse().multiply(pCtm); } catch (_e) { m = null; }
    }
    var pts = [];
    for (var i = 0; i <= steps; i++) {
      var pt = pathEl.getPointAtLength((total * i) / steps);
      var px = m ? (m.a * pt.x + m.c * pt.y + m.e) : pt.x;
      var py = m ? (m.b * pt.x + m.d * pt.y + m.f) : pt.y;
      pts.push([round2(px), round2(py)]);
    }
    return pts;
  }

  function unionBoxes(boxes) {
    var minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (var i = 0; i < boxes.length; i++) {
      var b = boxes[i];
      if (b.x < minX) minX = b.x;
      if (b.y < minY) minY = b.y;
      if (b.x + b.w > maxX) maxX = b.x + b.w;
      if (b.y + b.h > maxY) maxY = b.y + b.h;
    }
    return {
      x: round2(minX),
      y: round2(minY),
      w: round2(maxX - minX),
      h: round2(maxY - minY),
    };
  }

  function svgLabel(svg, idx) {
    if (svg.id) return "#" + svg.id;
    var p = svg.parentElement;
    if (p && p.id) return "#" + p.id + " svg";
    var aria = svg.getAttribute("aria-label");
    if (aria) return "svg[" + aria.slice(0, 40) + "]";
    return "svg#" + idx;
  }

  function describeEl(el) {
    var s = el.tagName.toLowerCase();
    if (el.id) s += "#" + el.id;
    var cls = typeof el.className === "string" ? el.className.trim() : "";
    if (cls) s += "." + cls.split(/\\s+/).join(".");
    return s;
  }

  function directChildrenByTag(parent, tagLower) {
    var out = [];
    var kids = parent.children;
    for (var i = 0; i < kids.length; i++) {
      if (kids[i].tagName && kids[i].tagName.toLowerCase() === tagLower) {
        out.push(kids[i]);
      }
    }
    return out;
  }

  function collectNodeBoxes(svg, selector) {
    var out = [];
    var nodes = svg.querySelectorAll(selector);
    for (var i = 0; i < nodes.length; i++) {
      var g = nodes[i];
      if (!isElementVisible(g)) continue;
      var rects = directChildrenByTag(g, "rect");
      var boxes = [];
      for (var j = 0; j < rects.length; j++) {
        if (!isElementVisible(rects[j])) continue;
        var rb = bboxInSvg(rects[j], svg);
        if (rb && rb.w > 0 && rb.h > 0) boxes.push(rb);
      }
      if (!boxes.length) continue;
      var u = unionBoxes(boxes);
      var idSet = [];
      var keys = ["cluster", "primary", "id", "sec", "fid"];
      for (var k = 0; k < keys.length; k++) {
        var val = g.dataset ? g.dataset[keys[k]] : "";
        if (val && idSet.indexOf(val) < 0) idSet.push(val);
      }
      var lbl = g.getAttribute("aria-label") ||
        (g.dataset && (g.dataset.id || g.dataset.cluster || g.dataset.sec || g.dataset.fid)) ||
        (g.textContent || "").trim().replace(/\\s+/g, " ").slice(0, 48);
      out.push({ x: u.x, y: u.y, w: u.w, h: u.h, label: lbl, ids: idSet });
    }
    return out;
  }

  var docEl = document.documentElement;
  var mainEl = document.querySelector("main");
  var mainRect = null;
  if (mainEl && isElementVisible(mainEl)) {
    var mr = mainEl.getBoundingClientRect();
    if (mr.width > 0 && mr.height > 0) {
      mainRect = { x: round2(mr.left), y: round2(mr.top), w: round2(mr.width), h: round2(mr.height) };
    }
  }

  var fixedEls = [];
  if (document.body) {
    var all = document.body.querySelectorAll("*");
    for (var i = 0; i < all.length; i++) {
      var el = all[i];
      if (mainEl && (el === mainEl || el.contains(mainEl))) continue;
      var cs = window.getComputedStyle(el);
      if (cs.position !== "fixed") continue;
      if (cs.pointerEvents === "none") continue;
      if (!isElementVisible(el)) continue;
      var r = el.getBoundingClientRect();
      if (r.width <= 0 || r.height <= 0) continue;
      fixedEls.push({
        label: describeEl(el),
        x: round2(r.left),
        y: round2(r.top),
        w: round2(r.width),
        h: round2(r.height),
      });
    }
  }

  var required = {};
  for (var ri = 0; ri < requiredSelectors.length; ri++) {
    var sel = requiredSelectors[ri];
    var target = document.querySelector(sel);
    required[sel] = {
      present: Boolean(target),
      length: target ? (target.textContent || "").trim().length : 0,
    };
  }

  var svgsOut = [];
  var svgs = document.querySelectorAll("svg");
  for (var si = 0; si < svgs.length; si++) {
    var svg = svgs[si];
    if (svg.parentElement && svg.parentElement.closest("svg")) continue;
    if (!isElementVisible(svg)) continue;
    var sr = svg.getBoundingClientRect();
    if (sr.width <= 0 || sr.height <= 0) continue;
    var vb = parseViewBox(svg);
    if (!vb) continue;

    var texts = [];
    var textEls = svg.querySelectorAll("text");
    for (var ti = 0; ti < textEls.length; ti++) {
      var t = textEls[ti];
      if (t.closest("defs,marker,clipPath,mask,pattern,symbol")) continue;
      if (!isElementVisible(t)) continue;
      var txt = (t.textContent || "").trim().replace(/\\s+/g, " ");
      if (!txt) continue;
      var tb = bboxInSvg(t, svg);
      if (!tb || tb.w <= 0 || tb.h <= 0) continue;
      texts.push({ x: tb.x, y: tb.y, w: tb.w, h: tb.h, text: txt.slice(0, 60) });
    }

    var hNodes = collectNodeBoxes(svg, "g.h-node");
    var gNodes = collectNodeBoxes(svg, "g.g-node");

    var sepPaths = [];
    var sepEls = svg.querySelectorAll("path.h-edge.h-sep");
    for (var pi = 0; pi < sepEls.length; pi++) {
      var p = sepEls[pi];
      if (!isElementVisible(p)) continue;
      var d = p.getAttribute("d") || "";
      if (!d.trim()) continue;
      var ds = p.dataset || {};
      var needFallback = /[Aa]/.test(d);
      var pCtm = p.getScreenCTM ? p.getScreenCTM() : null;
      var sCtm = svg.getScreenCTM ? svg.getScreenCTM() : null;
      if (!needFallback && pCtm && sCtm) {
        try {
          var rel = sCtm.inverse().multiply(pCtm);
          if (Math.abs(rel.a - 1) > 1e-3 || Math.abs(rel.d - 1) > 1e-3 ||
              Math.abs(rel.b) > 1e-3 || Math.abs(rel.c) > 1e-3 ||
              Math.abs(rel.e) > 1e-3 || Math.abs(rel.f) > 1e-3) {
            needFallback = true;
          }
        } catch (_e) { /* keep d-based sampling */ }
      }
      var titleEl = directChildrenByTag(p, "title")[0];
      var pLabel = (ds.u && ds.v) ? (ds.u + " -> " + ds.v)
        : (titleEl ? (titleEl.textContent || "").trim().slice(0, 48) : ("sep#" + pi));
      sepPaths.push({
        d: d,
        label: pLabel,
        ids: [ds.u || "", ds.v || "", ds.from || "", ds.to || ""].filter(Boolean),
        fallbackSamples: needFallback ? samplePathFallback(p, svg) : [],
      });
    }

    var pillTextGroups = [];
    var groups = svg.querySelectorAll("g");
    for (var gi = 0; gi < groups.length; gi++) {
      var grp = groups[gi];
      if (grp.closest("defs,marker,clipPath,mask,pattern,symbol")) continue;
      if (!isElementVisible(grp)) continue;
      var gRects = directChildrenByTag(grp, "rect");
      if (!gRects.length) continue;
      var gTexts = directChildrenByTag(grp, "text");
      if (gTexts.length < 2) continue;
      var tBoxes = [];
      for (var gti = 0; gti < gTexts.length; gti++) {
        var gt = gTexts[gti];
        if (!isElementVisible(gt)) continue;
        var gTxt = (gt.textContent || "").trim().replace(/\\s+/g, " ");
        if (!gTxt) continue;
        var gtb = bboxInSvg(gt, svg);
        if (gtb && gtb.w > 0 && gtb.h > 0) {
          tBoxes.push({ x: gtb.x, y: gtb.y, w: gtb.w, h: gtb.h, text: gTxt.slice(0, 60) });
        }
      }
      if (tBoxes.length >= 2) {
        var gLbl = grp.getAttribute("aria-label") ||
          (grp.dataset && (grp.dataset.sec || grp.dataset.fid || grp.dataset.id || grp.dataset.cluster)) ||
          tBoxes[0].text;
        pillTextGroups.push({ label: gLbl, texts: tBoxes });
      }
    }

    svgsOut.push({
      id: svgLabel(svg, si),
      viewBox: vb,
      texts: texts,
      nodeGroups: { "h-node": hNodes, "g-node": gNodes },
      sepPaths: sepPaths,
      pillTextGroups: pillTextGroups,
    });
  }

  return {
    hash: window.location.hash || "",
    errors: Array.isArray(window.__csfSmokeErrors) ? window.__csfSmokeErrors.slice() : [],
    scrollWidth: docEl ? docEl.scrollWidth : 0,
    clientWidth: docEl ? docEl.clientWidth : 0,
    main: mainRect,
    fixed: fixedEls,
    required: required,
    svgs: svgsOut,
  };
}
"""


@dataclass(frozen=True)
class PageSpec:
    """Single URL target (relative HTML path plus optional fragment and required DOM nodes)."""

    rel_path: str
    fragment: str = ""
    required_non_empty: tuple[str, ...] = ()

    @property
    def label(self) -> str:
        return f"{self.rel_path}#{self.fragment}" if self.fragment else self.rel_path


DEFAULT_PAGES: tuple[PageSpec, ...] = (
    PageSpec("index.html"),
    PageSpec("class-inclusions/index.html"),
    PageSpec("maps/index.html"),
    PageSpec("maps/reductions.html"),
    PageSpec("maps/crypto.html"),
    PageSpec("maps/algorithms.html"),
    PageSpec("maps/models.html"),
    PageSpec("maps/blueprints.html"),
    PageSpec("maps/errata.html"),
    PageSpec("playground/index.html"),
    PageSpec("playground/index.html", "lab=reductions"),
    PageSpec("playground/index.html", "lab=sat"),
    PageSpec("playground/index.html", "lab=streaming"),
    PageSpec("playground/index.html", "lab=matching"),
    PageSpec("viz/index.html"),
    PageSpec("viz/index.html", "charts", required_non_empty=("#lede", "#digest")),
    PageSpec("viz/atlas.html"),
    PageSpec("viz/agents.html"),
    PageSpec("stats/index.html"),
    PageSpec("workflows/index.html"),
)


@dataclass(frozen=True)
class Box:
    """Axis-aligned 2D rectangle."""

    x: float
    y: float
    w: float
    h: float
    label: str = ""
    ids: tuple[str, ...] = ()

    @property
    def right(self) -> float:
        return self.x + self.w

    @property
    def bottom(self) -> float:
        return self.y + self.h


@dataclass(frozen=True)
class Finding:
    """Single deterministic layout or SVG failure."""

    page: str
    viewport: str
    check: str
    detail: str


class UnsupportedPathCommand(ValueError):
    """Raised when an SVG path ``d`` string contains a command without pure-Python sampling."""


# ---------------------------------------------------------------------------
# Pure-Python SVG path parsing & sampling
# ---------------------------------------------------------------------------


def parse_svg_path(d: str) -> list[tuple[str, tuple[float, ...]]]:
    """Parse an SVG path ``d`` attribute into normalized absolute ``L``, ``Q``, ``C`` segments.

    Supports ``M/m``, ``L/l``, ``H/h``, ``V/v``, ``Q/q``, ``T/t``, ``C/c``, ``S/s``, and ``Z/z``.
    Raises ``UnsupportedPathCommand`` on elliptical arcs (``A/a``) and ``ValueError`` on malformed
    parameter lists.
    """
    tokens = PATH_TOKEN_RE.findall(d)
    idx = 0
    n = len(tokens)
    segments: list[tuple[str, tuple[float, ...]]] = []
    cmd = ""
    cx = cy = 0.0
    sx = sy = 0.0
    last_cmd = ""
    last_ctrl: tuple[float, float] | None = None

    def is_cmd(tok: str) -> bool:
        return len(tok) == 1 and tok.isalpha()

    def take_num() -> float:
        nonlocal idx
        if idx >= n or is_cmd(tokens[idx]):
            raise ValueError(f"Missing numeric argument for SVG command {cmd!r} in {d!r}")
        val = float(tokens[idx])
        idx += 1
        return val

    while idx < n:
        if is_cmd(tokens[idx]):
            cmd = tokens[idx]
            idx += 1
        elif not cmd:
            raise ValueError(f"SVG path must start with a command: {d!r}")

        upper = cmd.upper()
        rel = cmd.islower()
        if upper == "A":
            raise UnsupportedPathCommand("Elliptical arc command 'A' requires fallback samples")
        if upper == "Z":
            if math.hypot(cx - sx, cy - sy) > 1e-9:
                segments.append(("L", (cx, cy, sx, sy)))
            cx, cy = sx, sy
            last_cmd = "Z"
            last_ctrl = None
            cmd = ""
            continue
        if upper == "M":
            nx, ny = take_num(), take_num()
            if rel:
                nx += cx
                ny += cy
            cx = sx = nx
            cy = sy = ny
            last_cmd = "M"
            last_ctrl = None
            # Subsequent coordinate pairs after M/m are implicit L/l commands per SVG spec.
            cmd = "l" if rel else "L"
            continue
        if upper == "L":
            nx, ny = take_num(), take_num()
            if rel:
                nx += cx
                ny += cy
            segments.append(("L", (cx, cy, nx, ny)))
            cx, cy = nx, ny
            last_cmd = "L"
            last_ctrl = None
        elif upper == "H":
            nx = take_num() + (cx if rel else 0.0)
            segments.append(("L", (cx, cy, nx, cy)))
            cx = nx
            last_cmd = "H"
            last_ctrl = None
        elif upper == "V":
            ny = take_num() + (cy if rel else 0.0)
            segments.append(("L", (cx, cy, cx, ny)))
            cy = ny
            last_cmd = "V"
            last_ctrl = None
        elif upper == "Q":
            qx, qy, nx, ny = take_num(), take_num(), take_num(), take_num()
            if rel:
                qx += cx
                qy += cy
                nx += cx
                ny += cy
            segments.append(("Q", (cx, cy, qx, qy, nx, ny)))
            last_ctrl = (qx, qy)
            cx, cy = nx, ny
            last_cmd = "Q"
        elif upper == "T":
            if last_cmd in ("Q", "T") and last_ctrl is not None:
                qx, qy = 2.0 * cx - last_ctrl[0], 2.0 * cy - last_ctrl[1]
            else:
                qx, qy = cx, cy
            nx, ny = take_num(), take_num()
            if rel:
                nx += cx
                ny += cy
            segments.append(("Q", (cx, cy, qx, qy, nx, ny)))
            last_ctrl = (qx, qy)
            cx, cy = nx, ny
            last_cmd = "T"
        elif upper == "C":
            c1x, c1y = take_num(), take_num()
            c2x, c2y = take_num(), take_num()
            nx, ny = take_num(), take_num()
            if rel:
                c1x += cx
                c1y += cy
                c2x += cx
                c2y += cy
                nx += cx
                ny += cy
            segments.append(("C", (cx, cy, c1x, c1y, c2x, c2y, nx, ny)))
            last_ctrl = (c2x, c2y)
            cx, cy = nx, ny
            last_cmd = "C"
        elif upper == "S":
            if last_cmd in ("C", "S") and last_ctrl is not None:
                c1x, c1y = 2.0 * cx - last_ctrl[0], 2.0 * cy - last_ctrl[1]
            else:
                c1x, c1y = cx, cy
            c2x, c2y = take_num(), take_num()
            nx, ny = take_num(), take_num()
            if rel:
                c2x += cx
                c2y += cy
                nx += cx
                ny += cy
            segments.append(("C", (cx, cy, c1x, c1y, c2x, c2y, nx, ny)))
            last_ctrl = (c2x, c2y)
            cx, cy = nx, ny
            last_cmd = "S"
        else:
            raise UnsupportedPathCommand(f"Unsupported SVG path command {cmd!r}")

    return segments


def sample_svg_path(
    d: str,
    *,
    step: float = 4.0,
    min_samples_per_segment: int = 16,
) -> list[tuple[float, float]]:
    """Sample points along an SVG path ``d`` string in SVG user units."""
    if step <= 0:
        raise ValueError("step must be positive")
    segments = parse_svg_path(d)
    pts: list[tuple[float, float]] = []
    for kind, coords in segments:
        if kind == "L":
            x0, y0, x1, y1 = coords
            est = math.hypot(x1 - x0, y1 - y0)
            n = max(min_samples_per_segment, int(math.ceil(est / step)))
            start = 0 if not pts else 1
            for i in range(start, n + 1):
                t = i / n
                pts.append((x0 + (x1 - x0) * t, y0 + (y1 - y0) * t))
        elif kind == "Q":
            x0, y0, qx, qy, x1, y1 = coords
            est = math.hypot(qx - x0, qy - y0) + math.hypot(x1 - qx, y1 - qy)
            n = max(min_samples_per_segment, int(math.ceil(est / step)))
            start = 0 if not pts else 1
            for i in range(start, n + 1):
                t = i / n
                mt = 1.0 - t
                px = mt * mt * x0 + 2.0 * mt * t * qx + t * t * x1
                py = mt * mt * y0 + 2.0 * mt * t * qy + t * t * y1
                pts.append((px, py))
        elif kind == "C":
            x0, y0, c1x, c1y, c2x, c2y, x1, y1 = coords
            est = (
                math.hypot(c1x - x0, c1y - y0)
                + math.hypot(c2x - c1x, c2y - c1y)
                + math.hypot(x1 - c2x, y1 - c2y)
            )
            n = max(min_samples_per_segment, int(math.ceil(est / step)))
            start = 0 if not pts else 1
            for i in range(start, n + 1):
                t = i / n
                mt = 1.0 - t
                mt2 = mt * mt
                t2 = t * t
                px = mt2 * mt * x0 + 3.0 * mt2 * t * c1x + 3.0 * mt * t2 * c2x + t2 * t * x1
                py = mt2 * mt * y0 + 3.0 * mt2 * t * c1y + 3.0 * mt * t2 * c2y + t2 * t * y1
                pts.append((px, py))
    return pts


# ---------------------------------------------------------------------------
# Pure-Python geometry & layout checks
# ---------------------------------------------------------------------------


def rect_intersection(a: Box, b: Box) -> tuple[float, float]:
    """Return ``(overlap_width, overlap_height)`` between two rectangles (clamped at 0)."""
    ow = min(a.right, b.right) - max(a.x, b.x)
    oh = min(a.bottom, b.bottom) - max(a.y, b.y)
    return (max(0.0, ow), max(0.0, oh))


def boxes_overlap(a: Box, b: Box, *, tol: float = 0.5) -> bool:
    """Return True when two rectangles overlap by more than ``tol`` on both axes."""
    ow, oh = rect_intersection(a, b)
    return ow > tol and oh > tol


def same_row_text_overlap(
    a: Box,
    b: Box,
    *,
    x_tol: float = 0.5,
    min_y_ratio: float = 0.4,
) -> bool:
    """Return True when two sibling SVG ``<text>`` boxes share a row and overlap horizontally."""
    min_h = min(a.h, b.h)
    if min_h <= 0:
        return False
    ow, oh = rect_intersection(a, b)
    return oh > min_y_ratio * min_h and ow > x_tol


def box_inside_viewbox(box: Box, vb: Box, *, tol: float = 2.0) -> bool:
    """Return True when ``box`` lies inside ``vb`` up to ``tol`` SVG user units."""
    return (
        box.x >= vb.x - tol
        and box.y >= vb.y - tol
        and box.right <= vb.right + tol
        and box.bottom <= vb.bottom + tol
    )


def point_inside_viewbox(px: float, py: float, vb: Box, *, tol: float = 2.0) -> bool:
    """Return True when ``(px, py)`` lies inside ``vb`` up to ``tol`` SVG user units."""
    return (
        vb.x - tol <= px <= vb.right + tol
        and vb.y - tol <= py <= vb.bottom + tol
    )


def point_in_box(px: float, py: float, box: Box, *, margin: float = 0.0) -> bool:
    """Return True when ``(px, py)`` falls inside (or within ``margin`` of) ``box``."""
    return (
        box.x - margin <= px <= box.right + margin
        and box.y - margin <= py <= box.bottom + margin
    )


def is_top_chrome_bar(
    box: Box,
    *,
    max_height: float = 120.0,
    max_top: float = 64.0,
    max_bottom: float = 140.0,
) -> bool:
    """Return True for compact fixed header/top-navigation bars anchored near the top edge."""
    return box.h <= max_height and box.y <= max_top and box.bottom <= max_bottom


def fixed_covers_main(
    fixed: Box,
    main: Box,
    *,
    min_overlap: float = 24.0,
) -> tuple[float, float] | None:
    """Return ``(ow, oh)`` if a non-chrome fixed box covers ``main`` beyond ``min_overlap``."""
    if is_top_chrome_bar(fixed):
        return None
    ow, oh = rect_intersection(fixed, main)
    if ow > min_overlap and oh > min_overlap:
        return (ow, oh)
    return None


def find_overlapping_pairs(boxes: Sequence[Box], *, tol: float = 0.5) -> list[tuple[Box, Box, float, float]]:
    """Return all pairwise overlapping boxes with their intersection sizes."""
    hits: list[tuple[Box, Box, float, float]] = []
    for i in range(len(boxes)):
        for j in range(i + 1, len(boxes)):
            ow, oh = rect_intersection(boxes[i], boxes[j])
            if ow > tol and oh > tol:
                hits.append((boxes[i], boxes[j], ow, oh))
    return hits


def check_path_clearance(
    points: Sequence[tuple[float, float]],
    vb: Box,
    node_boxes: Sequence[Box],
    excluded_ids: set[str],
    *,
    vb_tol: float = 2.0,
    clearance: float = 0.0,
) -> list[str]:
    """Check sampled path points stay inside ``vb`` and clear unrelated node boxes."""
    issues: list[str] = []
    outside_pt: tuple[float, float] | None = None
    for px, py in points:
        if not point_inside_viewbox(px, py, vb, tol=vb_tol):
            outside_pt = (px, py)
            break
    if outside_pt is not None:
        issues.append(
            f"leaves viewBox [{vb.x:.1f},{vb.y:.1f},{vb.right:.1f},{vb.bottom:.1f}] "
            f"at ({outside_pt[0]:.1f},{outside_pt[1]:.1f})"
        )

    unrelated = [b for b in node_boxes if not (excluded_ids & set(b.ids))]
    hit_nodes: list[str] = []
    seen: set[str] = set()
    for node in unrelated:
        for px, py in points:
            if point_in_box(px, py, node, margin=clearance):
                key = node.label or ",".join(node.ids) or f"({node.x:.1f},{node.y:.1f})"
                if key not in seen:
                    seen.add(key)
                    hit_nodes.append(f"{key} at ({px:.1f},{py:.1f})")
                break
    if hit_nodes:
        issues.append("crosses unrelated node(s): " + ", ".join(sorted(hit_nodes)))
    return issues


def _box_from_dict(raw: dict, *, label_key: str = "label") -> Box:
    return Box(
        x=float(raw["x"]),
        y=float(raw["y"]),
        w=float(raw["w"]),
        h=float(raw["h"]),
        label=str(raw.get(label_key, "")),
        ids=tuple(str(v) for v in raw.get("ids", ())),
    )


def evaluate_snapshot(
    spec: PageSpec,
    viewport: tuple[int, int],
    snapshot: dict,
    *,
    overflow_tol: float = 2.0,
    viewbox_tol: float = 2.0,
    fixed_min_overlap: float = 24.0,
) -> list[Finding]:
    """Evaluate a browser DOM/SVG probe snapshot and return deterministic findings."""
    vp = f"{viewport[0]}x{viewport[1]}"
    page = spec.label
    findings: list[Finding] = []

    # 1. Uncaught JavaScript runtime errors.
    for err in snapshot.get("errors", ()):
        findings.append(Finding(page, vp, "js-error", str(err)))

    # 2. Unexpected visible `position: fixed` element covering `<main>`.
    main_raw = snapshot.get("main")
    if isinstance(main_raw, dict):
        main_box = _box_from_dict(main_raw)
        for fixed_raw in snapshot.get("fixed", ()):
            fbox = _box_from_dict(fixed_raw)
            overlap = fixed_covers_main(fbox, main_box, min_overlap=fixed_min_overlap)
            if overlap is not None:
                ow, oh = overlap
                findings.append(
                    Finding(
                        page,
                        vp,
                        "fixed-overlay",
                        f"{fbox.label} ({fbox.w:.0f}x{fbox.h:.0f} at {fbox.x:.0f},{fbox.y:.0f}) "
                        f"overlaps <main> by {ow:.0f}x{oh:.0f}px",
                    )
                )

    # 3. Horizontal document overflow.
    scroll_w = float(snapshot.get("scrollWidth", 0))
    client_w = float(snapshot.get("clientWidth", 0))
    if client_w > 0 and scroll_w > client_w + overflow_tol:
        findings.append(
            Finding(
                page,
                vp,
                "horizontal-overflow",
                f"scrollWidth={scroll_w:.0f} > clientWidth={client_w:.0f} (+{scroll_w - client_w:.0f}px)",
            )
        )

    # 4. Visible SVG geometry checks.
    for svg in snapshot.get("svgs", ()):
        svg_id = str(svg.get("id", "svg"))
        vb_raw = svg.get("viewBox")
        if not isinstance(vb_raw, dict):
            continue
        vb = _box_from_dict(vb_raw)

        # 4a. Every visible SVG <text> fits inside its viewBox.
        for t_raw in svg.get("texts", ()):
            tbox = _box_from_dict(t_raw, label_key="text")
            if not box_inside_viewbox(tbox, vb, tol=viewbox_tol):
                findings.append(
                    Finding(
                        page,
                        vp,
                        "svg-text-clip",
                        f"{svg_id}: text {tbox.label!r} box "
                        f"[{tbox.x:.1f},{tbox.y:.1f},{tbox.right:.1f},{tbox.bottom:.1f}] "
                        f"outside viewBox [{vb.x:.1f},{vb.y:.1f},{vb.right:.1f},{vb.bottom:.1f}]",
                    )
                )

        # 4b. Non-overlapping node <rect> boxes inside `.h-node` and `.g-node`.
        node_groups = svg.get("nodeGroups", {})
        h_boxes = [_box_from_dict(b) for b in node_groups.get("h-node", ())]
        g_boxes = [_box_from_dict(b) for b in node_groups.get("g-node", ())]
        for kind, boxes in (("h-node", h_boxes), ("g-node", g_boxes)):
            for a, b, ow, oh in find_overlapping_pairs(boxes, tol=0.5):
                findings.append(
                    Finding(
                        page,
                        vp,
                        "svg-node-overlap",
                        f"{svg_id} ({kind}): {a.label!r} overlaps {b.label!r} by {ow:.1f}x{oh:.1f}",
                    )
                )

        # 4c. Sampled points along `<path class="h-edge h-sep">` stay inside viewBox and clear
        # unrelated `.h-node` `<rect>` boxes.
        for sep in svg.get("sepPaths", ()):
            d = str(sep.get("d", ""))
            sep_label = str(sep.get("label", "h-sep"))
            excluded = {str(v) for v in sep.get("ids", ()) if v}
            fallback = sep.get("fallbackSamples") or []
            if fallback:
                points = [(float(pt[0]), float(pt[1])) for pt in fallback]
            else:
                try:
                    points = sample_svg_path(d)
                except (UnsupportedPathCommand, ValueError) as exc:
                    findings.append(
                        Finding(page, vp, "svg-sep-path", f"{svg_id} ({sep_label}): {exc}")
                    )
                    continue
            for issue in check_path_clearance(
                points, vb, h_boxes, excluded, vb_tol=viewbox_tol, clearance=0.0
            ):
                findings.append(
                    Finding(page, vp, "svg-sep-path", f"{svg_id} ({sep_label}): {issue}")
                )

        # 4d. Sibling `<text>` elements inside the same SVG pill `<g>` must not overlap on one row.
        for grp in svg.get("pillTextGroups", ()):
            g_label = str(grp.get("label", "g"))
            tboxes = [_box_from_dict(t, label_key="text") for t in grp.get("texts", ())]
            for i in range(len(tboxes)):
                for j in range(i + 1, len(tboxes)):
                    if same_row_text_overlap(tboxes[i], tboxes[j]):
                        ow, oh = rect_intersection(tboxes[i], tboxes[j])
                        findings.append(
                            Finding(
                                page,
                                vp,
                                "svg-text-overlap",
                                f"{svg_id} ({g_label}): {tboxes[i].label!r} overlaps "
                                f"{tboxes[j].label!r} by {ow:.1f}x{oh:.1f}",
                            )
                        )

    # 5. Required non-empty DOM regions (e.g. `#lede` and `#digest` on `viz/index.html#charts`).
    req_map = snapshot.get("required", {})
    for sel in spec.required_non_empty:
        info = req_map.get(sel)
        if not isinstance(info, dict) or not info.get("present"):
            findings.append(Finding(page, vp, "missing-content", f"{sel} element missing"))
        elif int(info.get("length", 0)) <= 0:
            findings.append(Finding(page, vp, "empty-content", f"{sel} is empty"))

    return findings


def format_report(
    findings: Sequence[Finding],
    *,
    audited_pages: int,
    viewports: Sequence[tuple[int, int]],
    backend: str,
    site: Path,
) -> str:
    """Format a deterministic human-readable audit summary."""
    vp_text = ", ".join(f"{w}x{h}" for w, h in viewports)
    ordered = sorted(findings, key=lambda f: (f.page, f.viewport, f.check, f.detail))
    header = (
        f"site-smoke ({backend}): audited {audited_pages} page target(s) across "
        f"[{vp_text}] in {site}"
    )
    if not ordered:
        return f"PASS {header} — 0 violations"
    lines = [f"FAIL {header} — {len(ordered)} violation(s):"]
    for f in ordered:
        lines.append(f"  - [{f.check}] {f.page} @ {f.viewport}: {f.detail}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Offline copy preparation & Chrome probe injection
# ---------------------------------------------------------------------------


def strip_external_css_imports(css_text: str) -> str:
    """Strip external ``http(s)://`` ``@import`` directives so local audits never hit the network."""
    return EXTERNAL_CSS_IMPORT_RE.sub("", css_text)


def strip_external_html_refs(html_text: str) -> str:
    """Strip external ``@import`` lines inside inline ``<style>`` blocks and remote stylesheet links."""
    cleaned = STYLE_BLOCK_RE.sub(
        lambda m: m.group(1) + strip_external_css_imports(m.group(2)) + m.group(3),
        html_text,
    )
    return EXTERNAL_LINK_TAG_RE.sub("", cleaned)


def prepare_offline_site_copy(src: Path, dst: Path) -> None:
    """Copy ``src`` to ``dst``, stripping external CDN ``@import`` and remote stylesheet links."""
    shutil.copytree(src, dst, symlinks=False, dirs_exist_ok=True)
    for path in sorted(dst.rglob("*")):
        if not path.is_file():
            continue
        suffix = path.suffix.lower()
        if suffix == ".css":
            raw = path.read_text(encoding="utf-8", errors="replace")
            stripped = strip_external_css_imports(raw)
            if stripped != raw:
                path.write_text(stripped, encoding="utf-8")
        elif suffix in (".html", ".htm"):
            raw = path.read_text(encoding="utf-8", errors="replace")
            stripped = strip_external_html_refs(raw)
            if stripped != raw:
                path.write_text(stripped, encoding="utf-8")


def inject_chrome_audit(html_text: str, required_selectors: Sequence[str]) -> str:
    """Inject the shared error trap and deferred ``AUDIT_PROBE_JS`` runner into an HTML document."""
    trap_tag = f"<script>{ERROR_TRAP_JS}</script>"
    opts_json = json.dumps({"requiredSelectors": list(required_selectors)})
    runner_js = (
        "(function () {\n"
        '  "use strict";\n'
        f"  var probe = ({AUDIT_PROBE_JS});\n"
        f"  var opts = {opts_json};\n"
        "  function writeReport() {\n"
        "    var payload;\n"
        "    try {\n"
        "      payload = probe(opts);\n"
        "    } catch (err) {\n"
        "      var errs = Array.isArray(window.__csfSmokeErrors) ? window.__csfSmokeErrors.slice() : [];\n"
        '      errs.push("probe-error: " + (err && err.message ? err.message : String(err)));\n'
        '      payload = { hash: window.location.hash || "", errors: errs, scrollWidth: 0, clientWidth: 0, main: null, fixed: [], required: {}, svgs: [] };\n'
        "    }\n"
        f'    var el = document.getElementById("{REPORT_SCRIPT_ID}");\n'
        "    if (!el) {\n"
        '      el = document.createElement("script");\n'
        f'      el.id = "{REPORT_SCRIPT_ID}";\n'
        '      el.type = "application/json";\n'
        "      (document.body || document.documentElement).appendChild(el);\n"
        "    }\n"
        '    el.textContent = JSON.stringify(payload).replace(/</g, "\\\\u003c");\n'
        "  }\n"
        '  window.addEventListener("load", function () {\n'
        "    writeReport();\n"
        "    requestAnimationFrame(function () { requestAnimationFrame(writeReport); });\n"
        "  });\n"
        "})();"
    )
    runner_tag = f"<script>{runner_js}</script>"

    head_m = HEAD_OPEN_RE.search(html_text)
    if head_m:
        html_text = html_text[: head_m.end()] + trap_tag + html_text[head_m.end() :]
    else:
        html_text = trap_tag + html_text

    body_m = BODY_CLOSE_RE.search(html_text)
    if body_m:
        html_text = html_text[: body_m.start()] + runner_tag + html_text[body_m.start() :]
    else:
        html_text = html_text + runner_tag
    return html_text


def extract_chrome_report(dom_html: str) -> dict:
    """Extract the serialized audit JSON injected into Chrome ``--dump-dom`` output."""
    match = REPORT_TAG_RE.search(dom_html)
    if not match:
        raise RuntimeError(f"Chrome DOM output missing #{REPORT_SCRIPT_ID} payload")
    return json.loads(match.group(1))


# ---------------------------------------------------------------------------
# Fixture builder
# ---------------------------------------------------------------------------


def synthetic_zoo_index() -> dict:
    """Build the minimal synthetic doc-gen4 declaration index for ``tools/class_inclusions/build.py``."""
    return {
        "declarations": {
            f"Cslib.{name}": {
                "kind": "theorem",
                "docLink": f"./CslibFrontier/Complexity/Fixture.html#Cslib.{name}",
            }
            for name in SYNTHETIC_ZOO_THEOREMS
        }
    }


def build_fixture(output: Path, repo: Path = DEFAULT_REPO) -> Path:
    """Assemble a self-contained offline documentation fixture directory at ``output``."""
    repo = repo.resolve()
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)

    # Keep repeated runs idempotent when site_shell.py preserves index.html -> api.html.
    api_html = output / "api.html"
    if api_html.exists():
        api_html.unlink()

    (output / "style.css").write_text(DOCGEN_STYLE_EXCERPT, encoding="utf-8")
    (output / "navbar.html").write_text(FIXTURE_NAVBAR_HTML, encoding="utf-8")
    (output / "index.html").write_text(FIXTURE_INDEX_HTML, encoding="utf-8")
    (output / "favicon.svg").write_text(
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 16 16"></svg>\n',
        encoding="utf-8",
    )
    for stub_js in ("search.js", "expand-nav.js"):
        (output / stub_js).write_text("// offline smoke fixture stub\n", encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="csf-smoke-index-") as tmp_dir:
        index_path = Path(tmp_dir) / "declaration-data.bmp"
        index_path.write_text(json.dumps(synthetic_zoo_index()), encoding="utf-8")
        commands = (
            [
                sys.executable,
                "-B",
                str(repo / "tools/class_inclusions/build.py"),
                "--index",
                str(index_path),
                "--output",
                str(output / "class-inclusions"),
            ],
            [
                sys.executable,
                "-B",
                str(repo / "tools/maps/build.py"),
                "--repo",
                str(repo),
                "--output",
                str(output / "maps"),
            ],
            [
                sys.executable,
                "-B",
                str(repo / "tools/playground/build.py"),
                "--repo",
                str(repo),
                "--output",
                str(output / "playground"),
            ],
            [
                sys.executable,
                "-B",
                str(repo / "scripts/site_shell.py"),
                "--docs",
                str(output),
                "--repo",
                str(repo),
                "--sha",
                FIXTURE_SHA,
            ],
        )
        for cmd in commands:
            subprocess.run(cmd, check=True)
    return output


# ---------------------------------------------------------------------------
# Backends (Playwright & Chrome CLI)
# ---------------------------------------------------------------------------


def find_chrome_binary() -> str | None:
    """Locate a local Chrome or Chromium binary."""
    env_bin = os.environ.get("CHROME_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    for candidate in (
        "google-chrome",
        "chromium",
        "chromium-browser",
        "/usr/bin/google-chrome",
        "/usr/bin/chromium",
        "/usr/bin/chromium-browser",
    ):
        found = shutil.which(candidate) if "/" not in candidate else (
            candidate if Path(candidate).is_file() else None
        )
        if found:
            return found
    return None


def playwright_available() -> bool:
    """Return True when the optional ``playwright`` Python package is installed."""
    return importlib.util.find_spec("playwright.sync_api") is not None


def resolve_backend(requested: str) -> str:
    """Resolve ``auto|playwright|chrome`` to a concrete available backend name."""
    if requested == "playwright":
        if not playwright_available():
            raise RuntimeError("Requested --backend playwright, but `playwright` is not installed.")
        return "playwright"
    if requested == "chrome":
        if not find_chrome_binary():
            raise RuntimeError("Requested --backend chrome, but no Chrome/Chromium binary was found.")
        return "chrome"
    if requested == "auto":
        if playwright_available():
            return "playwright"
        if find_chrome_binary():
            return "chrome"
        raise RuntimeError(
            "No browser backend available: install `playwright` or ensure `google-chrome`/`chromium` is on PATH."
        )
    raise ValueError(f"Unknown backend: {requested!r}")


def discover_pages(
    site: Path,
    specs: Sequence[PageSpec] = DEFAULT_PAGES,
    only: Sequence[str] | None = None,
) -> list[PageSpec]:
    """Filter ``specs`` to pages present under ``site`` (and matching ``only`` if given)."""
    only_set = set(only) if only else None
    present: list[PageSpec] = []
    for spec in specs:
        if only_set is not None and spec.label not in only_set and spec.rel_path not in only_set:
            continue
        if (site / spec.rel_path).is_file():
            present.append(spec)
    return present


def parse_viewport(raw: str) -> tuple[int, int]:
    """Parse ``WxH`` viewport strings such as ``1440x1100``."""
    match = re.fullmatch(r"(\d+)[xX](\d+)", raw.strip())
    if not match:
        raise ValueError(f"Invalid viewport {raw!r}; expected WIDTHxHEIGHT (e.g. 1440x1100)")
    w, h = int(match.group(1)), int(match.group(2))
    if w <= 0 or h <= 0:
        raise ValueError(f"Viewport dimensions must be positive: {raw!r}")
    return (w, h)


def _merge_page_errors(snapshot: dict, page_errors: Sequence[str]) -> None:
    existing = list(snapshot.get("errors", ()))
    for pe in page_errors:
        core = pe.removeprefix("pageerror: ").strip()
        if core and any(core in cur for cur in existing):
            continue
        existing.append(pe)
    snapshot["errors"] = existing


class _QuietHTTPHandler(SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:  # noqa: A002
        return


def audit_with_playwright(
    site: Path,
    pages: Sequence[PageSpec],
    viewports: Sequence[tuple[int, int]],
    *,
    timeout_seconds: float = 30.0,
) -> list[Finding]:
    """Audit ``pages`` across ``viewports`` using Playwright Chromium over ``http://127.0.0.1``."""
    from playwright.sync_api import sync_playwright

    handler = partial(_QuietHTTPHandler, directory=str(site))
    server = ThreadingHTTPServer(("127.0.0.1", 0), handler)
    port = server.server_address[1]
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    findings: list[Finding] = []
    timeout_ms = int(timeout_seconds * 1000)

    def _route_filter(route) -> None:
        parsed = urlsplit(route.request.url)
        if parsed.scheme in ("http", "https") and parsed.hostname not in (
            "127.0.0.1",
            "localhost",
            "::1",
        ):
            route.abort()
        else:
            route.continue_()

    try:
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True)
            try:
                for vw, vh in viewports:
                    context = browser.new_context(viewport={"width": vw, "height": vh})
                    context.route("**/*", _route_filter)
                    try:
                        for spec in pages:
                            page_errors: list[str] = []
                            page = context.new_page()
                            try:
                                page.add_init_script(ERROR_TRAP_JS)
                                page.on(
                                    "pageerror",
                                    lambda exc, buf=page_errors: buf.append(f"pageerror: {exc}"),
                                )
                                encoded_path = quote(spec.rel_path, safe="/")
                                url = f"http://127.0.0.1:{port}/{encoded_path}"
                                if spec.fragment:
                                    url += f"#{spec.fragment}"
                                page.goto(url, wait_until="load", timeout=timeout_ms)
                                try:
                                    page.wait_for_load_state(
                                        "networkidle", timeout=min(timeout_ms, 5000)
                                    )
                                except Exception:
                                    pass
                                page.evaluate(
                                    "() => new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)))"
                                )
                                opts = {"requiredSelectors": list(spec.required_non_empty)}
                                snapshot = page.evaluate(
                                    f"({AUDIT_PROBE_JS})({json.dumps(opts)})"
                                )
                                _merge_page_errors(snapshot, page_errors)
                                findings.extend(evaluate_snapshot(spec, (vw, vh), snapshot))
                            finally:
                                page.close()
                    finally:
                        context.close()
            finally:
                browser.close()
    finally:
        server.shutdown()
        server.server_close()
    return findings


def audit_with_chrome(
    site: Path,
    pages: Sequence[PageSpec],
    viewports: Sequence[tuple[int, int]],
    *,
    timeout_seconds: float = 30.0,
    chrome_profile: Path | None = None,
) -> list[Finding]:
    """Audit ``pages`` across ``viewports`` using Chrome CLI ``--dump-dom`` on an offline copy."""
    chrome = find_chrome_binary()
    if not chrome:
        raise RuntimeError("No Chrome/Chromium binary found.")

    findings: list[Finding] = []
    with tempfile.TemporaryDirectory(prefix="csf-site-smoke-") as tmp_root_str:
        tmp_root = Path(tmp_root_str)
        work_site = tmp_root / "site"
        prepare_offline_site_copy(site, work_site)

        profile_dir = tmp_root / "profile"
        if chrome_profile is not None:
            shutil.copytree(chrome_profile, profile_dir, symlinks=False)
        else:
            profile_dir.mkdir(parents=True, exist_ok=True)

        # Group required selectors by HTML file so each unique page is instrumented once.
        req_by_file: dict[str, list[str]] = {}
        for spec in pages:
            bucket = req_by_file.setdefault(spec.rel_path, [])
            for sel in spec.required_non_empty:
                if sel not in bucket:
                    bucket.append(sel)

        for rel_path, req_sels in req_by_file.items():
            html_file = work_site / rel_path
            raw = html_file.read_text(encoding="utf-8", errors="replace")
            html_file.write_text(inject_chrome_audit(raw, req_sels), encoding="utf-8")

        for vw, vh in viewports:
            for spec in pages:
                target = (work_site / spec.rel_path).resolve()
                url = target.as_uri()
                if spec.fragment:
                    url += f"#{spec.fragment}"
                cmd = [
                    chrome,
                    "--headless=new",
                    f"--user-data-dir={profile_dir}",
                    "--disable-background-networking",
                    "--no-sandbox",
                    "--disable-gpu",
                    "--disable-dev-shm-usage",
                    "--no-first-run",
                    "--disable-extensions",
                    f"--window-size={vw},{vh}",
                    "--virtual-time-budget=1500",
                    "--dump-dom",
                    url,
                ]
                proc = subprocess.run(
                    cmd,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=timeout_seconds,
                    check=False,
                )
                if proc.returncode != 0:
                    stderr_head = (proc.stderr or "").strip().splitlines()[:3]
                    detail = "; ".join(stderr_head) or f"exit code {proc.returncode}"
                    findings.append(
                        Finding(spec.label, f"{vw}x{vh}", "browser-error", detail)
                    )
                    continue
                try:
                    snapshot = extract_chrome_report(proc.stdout)
                except (RuntimeError, json.JSONDecodeError) as exc:
                    findings.append(
                        Finding(spec.label, f"{vw}x{vh}", "probe-error", str(exc))
                    )
                    continue
                findings.extend(evaluate_snapshot(spec, (vw, vh), snapshot))
    return findings


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--site", type=Path, help="assembled site directory to audit")
    parser.add_argument(
        "--build-fixture",
        type=Path,
        help="build a self-contained assembled site fixture in DIR",
    )
    parser.add_argument(
        "--repo",
        type=Path,
        default=DEFAULT_REPO,
        help="repository root used with --build-fixture (default: repository root)",
    )
    parser.add_argument(
        "--backend",
        choices=("auto", "playwright", "chrome"),
        default="auto",
        help="headless browser backend (default: auto)",
    )
    parser.add_argument(
        "--pages",
        nargs="+",
        help="optional subset of page labels or relative paths to audit",
    )
    parser.add_argument(
        "--viewports",
        nargs="+",
        help="optional WIDTHxHEIGHT viewports (default: 1440x1100 800x1000 390x844)",
    )
    parser.add_argument(
        "--chrome-profile",
        type=Path,
        help="optional Chrome profile directory to copy into the temporary --user-data-dir",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=30.0,
        help="per-page browser timeout in seconds (default: 30)",
    )
    args = parser.parse_args(argv)

    if args.build_fixture is None and args.site is None:
        parser.error("at least one of --site or --build-fixture is required")

    if args.build_fixture is not None:
        if not args.repo.is_dir():
            print(f"error: repository directory not found: {args.repo}", file=sys.stderr)
            return 2
        built = build_fixture(args.build_fixture, repo=args.repo)
        print(f"Built site smoke fixture in {built}")
        if args.site is None:
            return 0

    site = args.site
    assert site is not None
    if not site.is_dir():
        print(f"error: site directory does not exist: {site}", file=sys.stderr)
        return 2

    if args.chrome_profile is not None and not args.chrome_profile.is_dir():
        print(f"error: chrome profile directory does not exist: {args.chrome_profile}", file=sys.stderr)
        return 2

    try:
        viewports = (
            tuple(parse_viewport(v) for v in args.viewports)
            if args.viewports
            else DEFAULT_VIEWPORTS
        )
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    pages = discover_pages(site, only=args.pages)
    if not pages:
        print(f"error: no auditable pages found in {site}", file=sys.stderr)
        return 2

    try:
        backend = resolve_backend(args.backend)
    except (RuntimeError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    if backend == "playwright":
        findings = audit_with_playwright(
            site, pages, viewports, timeout_seconds=args.timeout
        )
    else:
        findings = audit_with_chrome(
            site,
            pages,
            viewports,
            timeout_seconds=args.timeout,
            chrome_profile=args.chrome_profile,
        )

    print(
        format_report(
            findings,
            audited_pages=len(pages),
            viewports=viewports,
            backend=backend,
            site=site,
        )
    )
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
