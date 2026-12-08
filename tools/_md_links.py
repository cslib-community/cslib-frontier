# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Shared linear-time Markdown `[label](target)` link scanner (stdlib only)."""

from __future__ import annotations

import re
from typing import Iterator

_WS_RE = re.compile(r"\s")


def iter_md_links(text: str, *, allow_ws: bool = True) -> Iterator[tuple[int, int, str, str]]:
    """Yield `(start, end, label, target)` for every Markdown `[label](target)` link in O(n) time.

    When `allow_ws` is False, candidate links whose `target` contains any whitespace character are
    skipped while keeping worst-case runtime strictly linear via monotonic cursor caches.
    """
    n = len(text)
    i = 0
    cached_rparen = -1
    cached_ws = -1
    while i < n:
        open_b = text.find("[", i)
        if open_b < 0:
            return
        close_b = text.find("]", open_b + 1)
        if close_b < 0:
            return
        if close_b == open_b + 1 or close_b + 1 >= n or text[close_b + 1] != "(":
            i = close_b + 1
            continue
        url_start = close_b + 2
        if cached_rparen < url_start:
            cached_rparen = text.find(")", url_start)
            if cached_rparen < 0:
                return
        close_p = cached_rparen
        if close_p == url_start:
            i = close_p + 1
            continue
        if not allow_ws:
            if cached_ws < url_start:
                wm = _WS_RE.search(text, url_start)
                cached_ws = wm.start() if wm else n
            if cached_ws < close_p:
                i = url_start
                continue
        yield open_b, close_p + 1, text[open_b + 1 : close_b], text[url_start:close_p]
        i = close_p + 1


def strip_md_links(text: str, *, allow_ws: bool = True) -> str:
    """Replace every Markdown `[label](target)` link with `label` in O(n) time."""
    if "[" not in text:
        return text
    out: list[str] = []
    pos = 0
    for start, end, label, _ in iter_md_links(text, allow_ws=allow_ws):
        out.append(text[pos:start])
        out.append(label)
        pos = end
    if pos == 0:
        return text
    out.append(text[pos:])
    return "".join(out)


def search_md_link(text: str, *, allow_ws: bool = True) -> tuple[str, str] | None:
    """Return `(label, target)` for the first Markdown `[label](target)` link, or `None`."""
    for _, _, label, target in iter_md_links(text, allow_ws=allow_ws):
        return label, target
    return None
