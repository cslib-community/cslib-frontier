#!/usr/bin/env python3
"""Verify remote cache availability for release tags and generate GC pin files.

Subcommands:
  pins   Emit 40-hex commit SHAs for Lean-version release tags (matching
         `.github/workflows/release.yml`) in the format accepted by
         `cache-origin gc --pin-file`.
  check  Check whether one or more commit/toolchain pairs (or release tags)
         have reachable remote Lake cache mappings on configured origins.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from urllib.parse import urlsplit

SCOPE = "cslib-community/complexitylib"
DEFAULT_ORIGINS = (
    "https://storage.googleapis.com/complexitylib-lake-cache",
    "https://complexitycache.csail.mit.edu",
)
RELEASE_TAG_RE = re.compile(r"\Av[0-9]+\.[0-9]+\.[0-9]+(?:-rc[0-9]+)?\Z")
COMMIT_SHA_RE = re.compile(r"\A[0-9a-f]{40}\Z")
TOOLCHAIN_SCOPE_RE = re.compile(r"\A[A-Za-z0-9_.+-]+\Z")
MAPPING_VERSION = b'"2026-03-17"'
INPUT_HASH_RE = re.compile(r"\A[0-9a-f]{16}\Z")
ARCHIVE_NAME_RE = re.compile(r"\A[0-9a-f]{16}\.ltar\Z")
ROOT = Path(__file__).resolve().parents[2]
USER_AGENT = "cslib-frontier-release-cache/1.0"


def encode_toolchain(raw: str) -> str:
    """Encode a `lean-toolchain` string into the cache path segment."""
    cleaned = raw.strip()
    encoded = cleaned.replace("/", "--").replace(":", "---")
    if (
        not TOOLCHAIN_SCOPE_RE.fullmatch(encoded)
        or ".." in encoded
        or encoded == "."
        or encoded.startswith("-")
    ):
        raise ValueError(f"Unsupported toolchain scope: {raw!r}")
    return encoded


def validate_origin(url: str) -> str:
    """Validate an origin base URL (HTTPS, or loopback HTTP for local tests)."""
    stripped = url.rstrip("/")
    parsed = urlsplit(stripped)
    if parsed.scheme == "https":
        if not parsed.hostname or parsed.username or parsed.password or parsed.query or parsed.fragment:
            raise ValueError(f"Invalid cache origin URL: {url!r}")
        return stripped
    if parsed.scheme == "http" and parsed.hostname in ("127.0.0.1", "localhost", "::1"):
        if parsed.username or parsed.password or parsed.query or parsed.fragment:
            raise ValueError(f"Invalid local cache origin URL: {url!r}")
        return stripped
    raise ValueError(f"Origin URL must use https:// (or loopback http:// for tests): {url!r}")


def mapping_url(origin: str, toolchain: str, revision: str) -> str:
    """Return the canonical r0 mapping URL for a revision and toolchain."""
    if not COMMIT_SHA_RE.fullmatch(revision):
        raise ValueError(f"Invalid 40-hex commit revision: {revision!r}")
    base = validate_origin(origin)
    encoded_tc = encode_toolchain(toolchain)
    return f"{base}/r0/{SCOPE}/tc/{encoded_tc}/{revision}.jsonl"


def artifact_url(origin: str, archive_name: str) -> str:
    """Return the canonical a0 artifact URL for a `.ltar` archive name from a mapping."""
    if not ARCHIVE_NAME_RE.fullmatch(archive_name):
        raise ValueError(f"Invalid archive name: {archive_name!r}")
    base = validate_origin(origin)
    stem = archive_name[:-5]
    return f"{base}/a0/{SCOPE}/{stem}.art"


def parse_mapping_bytes(payload: bytes) -> list[str]:
    """Validate a Lake r0 mapping payload and return unique sorted archive names."""
    lines = payload.splitlines()
    if not lines or lines[0].rstrip(b"\r") != MAPPING_VERSION:
        raise ValueError("Missing or unsupported mapping version header")
    seen_inputs: set[str] = set()
    archives: set[str] = set()
    for line_no, raw_line in enumerate(lines[1:], 2):
        try:
            row = json.loads(raw_line.decode("utf-8"))
        except (UnicodeDecodeError, ValueError) as exc:
            raise ValueError(f"Invalid mapping row {line_no}") from exc
        if (
            not isinstance(row, list)
            or len(row) != 2
            or not isinstance(row[0], str)
            or not INPUT_HASH_RE.fullmatch(row[0])
            or not isinstance(row[1], str)
            or not ARCHIVE_NAME_RE.fullmatch(row[1])
        ):
            raise ValueError(f"Unsupported mapping row {line_no}")
        if row[0] in seen_inputs:
            raise ValueError(f"Duplicate input hash at mapping row {line_no}")
        seen_inputs.add(row[0])
        archives.add(row[1])
    if not archives:
        raise ValueError("Empty mapping")
    return sorted(archives)


def git_output(repo: Path, args: list[str]) -> str:
    result = subprocess.run(
        ["git", "-C", str(repo), *args],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        stdin=subprocess.DEVNULL,
        text=True,
        timeout=30,
        check=False,
    )
    if result.returncode != 0:
        msg = result.stderr.strip() or result.stdout.strip() or f"exit {result.returncode}"
        raise RuntimeError(f"git {' '.join(args)} failed: {msg}")
    return result.stdout


def list_release_tags(repo: Path) -> list[tuple[str, str]]:
    """Return sorted (tag_name, peeled_commit_sha) pairs for Lean-version release tags."""
    out = git_output(repo, ["tag", "--list"])
    tags = sorted(t.strip() for t in out.splitlines() if RELEASE_TAG_RE.fullmatch(t.strip()))
    resolved: list[tuple[str, str]] = []
    for tag in tags:
        sha = git_output(repo, ["rev-list", "-n", "1", f"refs/tags/{tag}"]).strip()
        if not COMMIT_SHA_RE.fullmatch(sha):
            raise RuntimeError(f"Tag {tag!r} resolved to invalid commit {sha!r}")
        resolved.append((tag, sha))
    return resolved


def resolve_ref(repo: Path, ref: str) -> tuple[str, str]:
    sha = git_output(repo, ["rev-list", "-n", "1", ref]).strip()
    if not COMMIT_SHA_RE.fullmatch(sha):
        raise RuntimeError(f"Ref {ref!r} resolved to invalid commit {sha!r}")
    return ref, sha


def toolchain_at_commit(repo: Path, revision: str) -> str:
    return git_output(repo, ["show", f"{revision}:lean-toolchain"]).strip()


def format_pin_lines(entries: list[tuple[str, str]], *, with_comments: bool = True) -> str:
    """Format (label, sha) pairs into a deterministic `cache-origin gc --pin-file` body."""
    by_sha: dict[str, list[str]] = {}
    for label, sha in entries:
        if not COMMIT_SHA_RE.fullmatch(sha):
            raise ValueError(f"Invalid commit SHA: {sha!r}")
        by_sha.setdefault(sha, [])
        if label not in by_sha[sha]:
            by_sha[sha].append(label)
    lines: list[str] = []
    for sha in sorted(by_sha):
        if with_comments:
            labels = ", ".join(sorted(by_sha[sha]))
            lines.append(f"{sha} # {labels}")
        else:
            lines.append(sha)
    return ("\n".join(lines) + "\n") if lines else ""


def _http_request(url: str, method: str, timeout: float) -> tuple[int, dict[str, str], bytes]:
    req = urllib.request.Request(url, method=method, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            headers = {k.lower(): v for k, v in resp.headers.items()}
            body = resp.read() if method == "GET" else b""
            return resp.status, headers, body
    except urllib.error.HTTPError as exc:
        return exc.code, {}, b""


def probe_origin(
    origin: str,
    toolchain: str,
    revision: str,
    *,
    timeout: float = 10.0,
    validate_mapping: bool = False,
    check_artifacts: int = 0,
) -> dict:
    """Probe one origin for a revision's mapping (and optionally sample its artifacts)."""
    url = mapping_url(origin, toolchain, revision)
    method = "GET" if (validate_mapping or check_artifacts > 0) else "HEAD"
    entry: dict = {
        "origin": validate_origin(origin),
        "url": url,
        "ok": False,
        "status": None,
        "error": None,
    }
    try:
        status, headers, body = _http_request(url, method, timeout)
    except Exception as exc:
        entry["error"] = str(exc)
        return entry
    entry["status"] = status
    if "content-length" in headers:
        entry["content_length"] = headers["content-length"]
    if "last-modified" in headers:
        entry["last_modified"] = headers["last-modified"]
    if status != 200:
        entry["error"] = f"HTTP {status}"
        return entry
    if validate_mapping or check_artifacts > 0:
        try:
            archives = parse_mapping_bytes(body)
        except ValueError as exc:
            entry["error"] = str(exc)
            return entry
        entry["archive_count"] = len(archives)
        if check_artifacts > 0:
            sampled = archives[:check_artifacts]
            missing: list[str] = []
            for name in sampled:
                a_url = artifact_url(origin, name)
                try:
                    a_status, _, _ = _http_request(a_url, "HEAD", timeout)
                except Exception as exc:
                    missing.append(f"{name}: {exc}")
                    continue
                if a_status != 200:
                    missing.append(f"{name}: HTTP {a_status}")
            entry["artifacts_checked"] = len(sampled)
            if missing:
                entry["missing_artifacts"] = missing
                entry["error"] = f"missing artifacts: {', '.join(missing[:3])}"
                return entry
    entry["ok"] = True
    return entry


def cmd_pins(args: argparse.Namespace) -> int:
    repo = Path(args.repo)
    entries = list_release_tags(repo)
    for ref in args.include_ref or []:
        entries.append(resolve_ref(repo, ref))
    text = format_pin_lines(entries, with_comments=not args.no_comments)
    if args.output:
        Path(args.output).write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    repo = Path(args.repo)
    origins = tuple(validate_origin(u) for u in (args.origin or DEFAULT_ORIGINS))
    targets: list[tuple[str, str, str]] = []
    if args.all_release_tags:
        for tag, sha in list_release_tags(repo):
            targets.append((tag, sha, toolchain_at_commit(repo, sha)))
    for tag in args.tag or []:
        _, sha = resolve_ref(repo, f"refs/tags/{tag}")
        tc = args.toolchain or toolchain_at_commit(repo, sha)
        targets.append((tag, sha, tc))
    if args.revision:
        tc = args.toolchain
        if not tc:
            tc = toolchain_at_commit(repo, args.revision)
        targets.append((args.revision[:12], args.revision, tc))
    if not targets:
        raise SystemExit("error: specify --revision, --tag, or --all-release-tags")

    results = []
    all_ok = True
    for label, sha, tc in targets:
        probes = [
            probe_origin(
                origin,
                tc,
                sha,
                timeout=args.timeout,
                validate_mapping=args.validate_mapping,
                check_artifacts=args.check_artifacts,
            )
            for origin in origins
        ]
        ok = all(p["ok"] for p in probes) if args.require_all_origins else any(p["ok"] for p in probes)
        if not ok:
            all_ok = False
        results.append({
            "label": label,
            "revision": sha,
            "toolchain": tc,
            "ok": ok,
            "origins": probes,
        })

    if args.json:
        print(json.dumps({"ok": all_ok, "targets": results}, indent=2))
    else:
        for item in results:
            status_word = "OK" if item["ok"] else "MISS"
            origin_summary = ", ".join(
                f"{p['origin']}={'200' if p['ok'] else (p['error'] or 'ERR')}"
                for p in item["origins"]
            )
            print(f"[{status_word}] {item['label']} ({item['revision'][:12]}, {item['toolchain']}): {origin_summary}")
    return 0 if all_ok else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    p_pins = sub.add_parser("pins", help="Emit 40-hex commit pins for Lean-version release tags.")
    p_pins.add_argument("--repo", default=str(ROOT), help="Git repository path (default: repo root).")
    p_pins.add_argument("--include-ref", action="append", help="Additional Git ref to pin (repeatable).")
    p_pins.add_argument("--no-comments", action="store_true", help="Omit `# <tag>` comments.")
    p_pins.add_argument("--output", help="Write pin list to this file instead of stdout.")
    p_pins.set_defaults(func=cmd_pins)

    p_check = sub.add_parser("check", help="Verify remote cache availability for commits or release tags.")
    p_check.add_argument("--repo", default=str(ROOT), help="Git repository path (default: repo root).")
    p_check.add_argument("--revision", help="40-hex commit SHA to check.")
    p_check.add_argument("--toolchain", help="Explicit lean-toolchain value (default: read from commit).")
    p_check.add_argument("--tag", action="append", help="Release tag name to check (repeatable).")
    p_check.add_argument("--all-release-tags", action="store_true", help="Check all matching release tags.")
    p_check.add_argument("--origin", action="append", help="Cache origin base URL (repeatable; replaces defaults).")
    p_check.add_argument("--require-all-origins", action="store_true", help="Require HTTP 200 on every configured origin.")
    p_check.add_argument("--validate-mapping", action="store_true", help="GET and validate the mapping JSONL payload.")
    p_check.add_argument("--check-artifacts", type=int, default=0, help="HEAD-check up to N referenced `.art` files.")
    p_check.add_argument("--timeout", type=float, default=10.0, help="Per-request HTTP timeout in seconds.")
    p_check.add_argument("--json", action="store_true", help="Emit machine-readable JSON output.")
    p_check.set_defaults(func=cmd_check)
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
