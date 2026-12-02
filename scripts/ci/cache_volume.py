#!/usr/bin/env python3
"""Keep `.lake/packages` on the runner's cache volume between merge-group jobs (#10370).

A Namespace runner whose profile has a cache volume mounts it at `$NSC_CACHE_PATH`. A job starts
with the contents some earlier job left there, or with an empty volume: the provider does not
promise either, and commits a job's writes only when the job succeeds
(scripts/cache/README.md).

    cache_volume.py attach   before `.lake/packages` is restored from the Actions cache
    cache_volume.py seal     after a successful build

`attach` bind-mounts `<volume>/cslib-frontier/lake-packages/<PACKAGES_KEY>` on `.lake/packages`
and writes the step outputs `attached` and `hit`. `hit` is true only when an earlier job sealed
that directory; otherwise the directory starts empty, and the Actions cache restore that follows
fills the volume through the mount. Directories of other keys are deleted first, so the volume
holds one set of packages. `seal` marks the directory complete for later jobs. The workflow runs
it only when the Actions cache supplied the packages, so the volume only ever holds a copy of an
entry that `main` saved.

Without a volume, with an unusable key or when `.lake/packages` already has contents, `attach`
reports `attached=false` and changes nothing. Both commands always exit 0.
"""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

NAMESPACE = "cslib-frontier/lake-packages"
TARGET = Path(".lake/packages")
MARKER_SUFFIX = ".complete"
KEY = re.compile(r"lake-packages-[A-Za-z0-9._-]+")


def output(**values) -> None:
    lines = "".join(f"{name.replace('_', '-')}={str(value).lower()}\n"
                    for name, value in values.items())
    print(lines, end="")
    if path := os.environ.get("GITHUB_OUTPUT"):
        with open(path, "a", encoding="utf-8") as stream:
            stream.write(lines)


def locate():
    """The directory and marker for PACKAGES_KEY, or a reason why the volume is not usable."""
    volume = os.environ.get("NSC_CACHE_PATH", "")
    key = os.environ.get("PACKAGES_KEY", "")
    if not volume:
        return None, "this runner has no cache volume (NSC_CACHE_PATH is unset)"
    if not os.path.isdir(volume) or not os.access(volume, os.W_OK | os.X_OK):
        return None, f"{volume} is not a writable directory"
    if not KEY.fullmatch(key):
        return None, f"PACKAGES_KEY is not a packages key: {key!r}"
    base = Path(volume) / NAMESPACE
    return (base / key, base / (key + MARKER_SUFFIX)), None


def bind(source: Path, target: Path) -> None:
    subprocess.run(["sudo", "mount", "--bind", str(source), str(target)], check=True)


def attach(target: Path = TARGET, mount=bind) -> int:
    located, problem = locate()
    if located is None:
        print(f"Not using a cache volume: {problem}.")
        output(attached=False, hit=False)
        return 0
    entry, marker = located
    try:
        if target.is_symlink() or (target.exists() and any(target.iterdir())):
            print(f"Not using the cache volume: {target} already has contents.")
            output(attached=False, hit=False)
            return 0
        entry.parent.mkdir(parents=True, exist_ok=True)
        for other in entry.parent.iterdir():
            if other not in (entry, marker):
                print(f"Deleting {other.name} from the cache volume.")
                shutil.rmtree(other) if other.is_dir() and not other.is_symlink() else other.unlink()
        hit = marker.is_file() and entry.is_dir()
        if not hit:
            # An unsealed directory is what a failed or canceled fill left behind.
            marker.unlink(missing_ok=True)
            if entry.exists():
                shutil.rmtree(entry)
            entry.mkdir()
        target.mkdir(parents=True, exist_ok=True)
        mount(entry, target)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"::warning title=Cache volume not attached::{error}")
        output(attached=False, hit=False)
        return 0
    print(f"{target} is {entry}; " +
          (f"sealed by {marker.read_text().strip()}." if hit else "empty, to be filled by this job."))
    output(attached=True, hit=hit)
    return 0


def seal(target: Path = TARGET) -> int:
    located, problem = locate()
    if located is None:
        print(f"Nothing to seal: {problem}.")
        return 0
    entry, marker = located
    try:
        if not entry.is_dir() or not target.is_dir() or not entry.samefile(target):
            print(f"Nothing to seal: {target} is not {entry}.")
        elif not any(entry.iterdir()):
            print(f"Nothing to seal: {entry} is empty.")
        else:
            marker.write_text(f"run {os.environ.get('GITHUB_RUN_ID', '?')} "
                              f"at {os.environ.get('GITHUB_SHA', '?')}\n")
            print(f"Sealed {entry} for later jobs.")
    except OSError as error:
        print(f"::warning title=Cache volume not sealed::{error}")
    return 0


if __name__ == "__main__":
    commands = {"attach": attach, "seal": seal}
    if len(sys.argv) != 2 or sys.argv[1] not in commands:
        raise SystemExit("usage: cache_volume.py attach|seal")
    raise SystemExit(commands[sys.argv[1]]())
