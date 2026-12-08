# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Supply-chain and safety invariants for GitHub Actions workflows and composite actions."""

from __future__ import annotations

from pathlib import Path
import re
import shutil
import subprocess
import unittest

try:
    import yaml
except ImportError:  # pragma: no cover - stdlib fallback for minimal Python environments
    yaml = None

ROOT = Path(__file__).resolve().parents[1]
WORKFLOWS_DIR = ROOT / ".github/workflows"
ACTIONS_DIR = ROOT / ".github/actions"

# External action uses must pin a full 40-char lowercase commit SHA with an inline version comment.
USES_LINE_RE = re.compile(r"^\s*(?:-\s+)?uses:\s*(.+?)\s*$")
PINNED_ACTION_RE = re.compile(
    r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}\s+#\s+\S+"
)

# Pre-existing jobs in lean_action_ci.yml (touched separately) not yet bounded by timeout-minutes;
# every other job across all workflows, and any newly added job, must declare timeout-minutes.
ALLOWLISTED_NO_TIMEOUT_JOBS: dict[str, frozenset[str]] = {
    "lean_action_ci.yml": frozenset(
        {"select-checks", "source-checks", "lean-checks", "ci-checks"}
    ),
}


def find_unpinned_uses(text: str) -> list[tuple[int, str]]:
    """Return `(line_number, value)` for every non-local `uses:` entry lacking a 40-char SHA pin."""
    bad: list[tuple[int, str]] = []
    in_block_scalar: int | None = None
    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        indent = len(line) - len(line.lstrip(" "))
        if in_block_scalar is not None:
            if stripped and indent <= in_block_scalar:
                in_block_scalar = None
            else:
                continue
        if not stripped or stripped.startswith("#"):
            continue
        if re.search(r":\s*[|>][+-]?\d*\s*(?:#.*)?$", stripped):
            in_block_scalar = indent
            continue
        match = USES_LINE_RE.match(line)
        if not match:
            continue
        value = match.group(1)
        if value.startswith("./"):
            continue
        if not PINNED_ACTION_RE.match(value):
            bad.append((lineno, value))
    return bad


def parse_workflow_jobs_stdlib(text: str) -> tuple[bool, dict[str, tuple[bool, bool]]]:
    """Parse `(has_top_permissions, {job_name: (has_permissions, has_timeout)})` using stdlib."""
    has_top_permissions = False
    jobs: dict[str, tuple[bool, bool]] = {}
    in_jobs = False
    current_job: str | None = None
    in_block_scalar: int | None = None

    for line in text.splitlines():
        stripped = line.strip()
        indent = len(line) - len(line.lstrip(" "))
        if in_block_scalar is not None:
            if stripped and indent <= in_block_scalar:
                in_block_scalar = None
            else:
                continue
        if not stripped or stripped.startswith("#"):
            continue
        if indent == 0:
            in_jobs = stripped == "jobs:"
            current_job = None
            if stripped == "permissions:" or stripped.startswith("permissions:"):
                has_top_permissions = True
        elif in_jobs and indent == 2 and stripped.endswith(":") and not stripped.startswith("-"):
            current_job = stripped[:-1].strip()
            jobs[current_job] = (False, False)
        elif in_jobs and current_job is not None and indent == 4:
            has_perm, has_timeout = jobs[current_job]
            if stripped == "permissions:" or stripped.startswith("permissions:"):
                has_perm = True
            elif stripped.startswith("timeout-minutes:"):
                has_timeout = True
            jobs[current_job] = (has_perm, has_timeout)
        if re.search(r":\s*[|>][+-]?\d*\s*(?:#.*)?$", stripped):
            in_block_scalar = indent

    return has_top_permissions, jobs


class WorkflowHardeningTests(unittest.TestCase):
    def workflow_paths(self) -> list[Path]:
        paths = sorted(WORKFLOWS_DIR.glob("*.yml"))
        self.assertTrue(paths, "expected at least one workflow file")
        return paths

    def action_paths(self) -> list[Path]:
        return sorted(ACTIONS_DIR.rglob("*.yml"))

    def test_all_workflows_and_actions_parse_as_valid_yaml(self):
        if yaml is None:
            self.skipTest("PyYAML not installed")
        for path in self.workflow_paths() + self.action_paths():
            with self.subTest(path=path.relative_to(ROOT)):
                data = yaml.safe_load(path.read_text(encoding="utf-8"))
                self.assertIsInstance(data, dict)

    def test_all_external_actions_are_pinned_to_full_commit_sha(self):
        for path in self.workflow_paths() + self.action_paths():
            text = path.read_text(encoding="utf-8")
            with self.subTest(path=path.relative_to(ROOT)):
                self.assertEqual(find_unpinned_uses(text), [])

    def test_unpinned_detector_rejects_tags_short_shas_and_missing_comments(self):
        sample = "\n".join([
            "jobs:",
            "  a:",
            "    steps:",
            "      - uses: ./local/action",
            "      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7.0.1",
            "      - uses: actions/checkout@v4",
            "      - uses: actions/checkout@3d3c42e5aac5",
            "      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1",
            "      - name: Ignore run body",
            "        run: |",
            "          uses: actions/not-a-step@v1",
        ])
        self.assertEqual(
            find_unpinned_uses(sample),
            [
                (6, "actions/checkout@v4"),
                (7, "actions/checkout@3d3c42e5aac5"),
                (8, "actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1"),
            ],
        )

    def test_all_workflows_declare_explicit_permissions(self):
        for path in self.workflow_paths():
            text = path.read_text(encoding="utf-8")
            has_top, jobs = parse_workflow_jobs_stdlib(text)
            with self.subTest(workflow=path.name):
                self.assertTrue(jobs, f"{path.name} has no jobs")
                if not has_top:
                    missing = [name for name, (has_p, _) in jobs.items() if not has_p]
                    self.assertEqual(missing, [], f"jobs missing permissions in {path.name}")
                if yaml is not None:
                    data = yaml.safe_load(text)
                    self.assertEqual(has_top, "permissions" in data)
                    if "permissions" not in data:
                        for jname, jcfg in (data.get("jobs") or {}).items():
                            self.assertIn("permissions", jcfg, f"{path.name}:{jname}")

    def test_pr_title_workflow_has_empty_permissions_and_timeout(self):
        text = (WORKFLOWS_DIR / "pr-title.yml").read_text(encoding="utf-8")
        self.assertIn("\npermissions: {}\n", text)
        has_top, jobs = parse_workflow_jobs_stdlib(text)
        self.assertTrue(has_top)
        self.assertEqual(jobs, {"check-title": (False, True)})
        if yaml is not None:
            data = yaml.safe_load(text)
            self.assertEqual(data["permissions"], {})
            self.assertEqual(data["jobs"]["check-title"]["timeout-minutes"], 5)

    def test_hardened_workflow_jobs_declare_positive_timeout_minutes(self):
        for path in self.workflow_paths():
            text = path.read_text(encoding="utf-8")
            _, jobs = parse_workflow_jobs_stdlib(text)
            allowed_missing = ALLOWLISTED_NO_TIMEOUT_JOBS.get(path.name, frozenset())
            with self.subTest(workflow=path.name):
                missing = [
                    name for name, (_, has_t) in jobs.items()
                    if not has_t and name not in allowed_missing
                ]
                self.assertEqual(missing, [], f"jobs missing timeout-minutes in {path.name}")
                if yaml is not None:
                    data = yaml.safe_load(text)
                    for jname, jcfg in (data.get("jobs") or {}).items():
                        if jname in allowed_missing and "timeout-minutes" not in jcfg:
                            continue
                        timeout = jcfg.get("timeout-minutes")
                        self.assertIsInstance(timeout, int, f"{path.name}:{jname}")
                        self.assertGreater(timeout, 0, f"{path.name}:{jname}")
                        self.assertLessEqual(timeout, 360, f"{path.name}:{jname}")

    def test_manual_workflow_uses_newline_delimited_xargs(self):
        text = (WORKFLOWS_DIR / "manual.yml").read_text(encoding="utf-8")
        self.assertIn("xargs -d '\\n' -r sudo rm -f --", text)
        self.assertNotIn("| xargs -r sudo rm -f --", text)

        if shutil.which("xargs") is None:
            self.skipTest("xargs not installed")
        version = subprocess.run(
            ["xargs", "--version"], text=True, capture_output=True, check=False
        )
        if version.returncode != 0 or "GNU" not in version.stdout:
            self.skipTest("GNU xargs required for -d '\\n'")
        # Empty input must not invoke the command.
        empty = subprocess.run(
            ["xargs", "-d", "\n", "-r", "printf", "[%s]\n"],
            input="", text=True, capture_output=True, check=True,
        )
        self.assertEqual(empty.stdout, "")
        # Spaces and quotes must stay intact as single path arguments.
        tricky = subprocess.run(
            ["xargs", "-d", "\n", "-r", "printf", "[%s]\n"],
            input="pkg with spaces 'quote' \"dbl\".deb\nplain.deb\n",
            text=True, capture_output=True, check=True,
        )
        self.assertEqual(
            tricky.stdout,
            "[pkg with spaces 'quote' \"dbl\".deb]\n[plain.deb]\n",
        )


if __name__ == "__main__":
    unittest.main()
