"""Which gates a pull request's changed files need before it may enter the merge queue.

policy/review.md ("Gates") explains the rules; the path lists here are their exact form.
"""

from __future__ import annotations

import fnmatch
from typing import NamedTuple

REVIEW, SOURCE, SCOPE = GATES = ("gate/review", "gate/source", "gate/scope")

RESULT_ENTRIES = "CslibFrontierResults/Entries/*"
BUILD_FILES = (".github/workflows/*", ".github/actions/*", "lean-toolchain", "*/lean-toolchain",
               "lakefile.*", "*/lakefile.*", "lake-manifest.json", "*/lake-manifest.json")
ALLOWLISTS = ("scripts/*_baseline.json", "scripts/*_allowlist.txt", "scripts/nolints-style.txt",
              "scripts/crypto_vectors/known_failures.json")
GOVERNANCE = ("policy/*", "AGENTS.md", ".agents/*", "review/rubrics/*", "CONTRIBUTING.md",
              "SECURITY.md", "CODE_OF_CONDUCT.md")
ENFORCEMENT = ("scripts/ci/*", "scripts/gate*.py", "scripts/queue_*.py", "scripts/gh_records.py",
               "scripts/review_pr.py", "scripts/check_*.py", "scripts/results_registry.py",
               "scripts/frontier_lint.py", "scripts/Check*.lean", "scripts/SigSnapshot.lean",
               "scripts/FastlaneAudit.lean", "scripts/SecurityPremises.lean",
               "scripts/FrontierLint.lean", "scripts/ExportResults.lean",
               "scripts/LeanOutputs.lean")
# Its entries differ in kind, so the reviewer decides whether a change to it needs `gate/scope`.
REVIEWER_JUDGED = "scripts/reduction_witnesses_baseline.json"


class ChangedFile(NamedTuple):
    path: str
    additions: int
    deletions: int


def _matches(path: str, patterns: tuple[str, ...]) -> bool:
    return any(fnmatch.fnmatchcase(path, pattern) for pattern in patterns)


def _scope_reason(files: list[ChangedFile]) -> str | None:
    """Why the diff needs a maintainer's sign-off (policy/review.md, "Gates")."""
    for file in files:
        if _matches(file.path, BUILD_FILES):
            return f"changes {file.path}"
        if (_matches(file.path, ALLOWLISTS) and file.path != REVIEWER_JUDGED
                and file.additions > 0):
            return f"adds to {file.path}"
    for name, patterns in (("policy", GOVERNANCE), ("enforcement scripts", ENFORCEMENT)):
        growth = sum(f.additions - f.deletions for f in files if _matches(f.path, patterns)
                     and not f.path.rsplit("/", 1)[-1].startswith("test_"))
        if growth > 0:
            return f"adds {growth} net lines to {name}"
    return None


def required_gates(files: list[ChangedFile]) -> dict[str, str]:
    """The gates a diff needs, each with what its decision covers."""
    gates = {REVIEW: "independent review"}
    if any(_matches(f.path, (RESULT_ENTRIES,)) for f in files):
        gates[SOURCE] = "independent check of the results entries against their sources"
    if reason := _scope_reason(files):
        gates[SCOPE] = f"maintainer sign-off: {reason}"
    return gates
