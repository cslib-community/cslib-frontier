#!/usr/bin/env python3
"""Serve `.lake/packages` to merge-group jobs from the runner's cache volume (#10370).

A Namespace runner whose profile has a cache volume mounts it at `$NSC_CACHE_PATH`. A job starts
with the contents some earlier job left there, or with an empty volume: the provider does not
promise either, and commits a job's writes only when the job succeeds
(scripts/cache/README.md).

    cache_volume.py attach   before `.lake/packages` is restored from the Actions cache
    cache_volume.py seal     right after that restore, when `attach` reported no hit

The volume's copy is `<volume>/cslib-frontier/lake-packages/<PACKAGES_KEY>`, and no step that
runs repository code can write to it through `.lake/packages`:

- `attach` finds a sealed copy whose file listing still matches the seal, and mounts it as the
  read-only lower layer of an overlay on `.lake/packages`. Whatever the job writes there goes to
  a tmpfs that ends with the job. Outputs: `attached=true`, `hit=true`.
- Otherwise `attach` empties the copy and bind-mounts it, so that the Actions cache restore, the
  only step that runs before `seal`, unpacks straight onto the volume (`hit=false`). `seal` then
  unmounts it. If RESTORED is `true` (the Actions cache had the exact entry, which only `main`
  saves), it records the listing, marks the copy complete and mounts it as on a hit; otherwise it
  deletes the copy and the job continues with a local `.lake/packages`, as without a volume.

Directories of other keys are deleted first, so the volume holds one set of packages. Without a
volume, with an unusable key or when `.lake/packages` already has contents, `attach` reports
`attached=false` and changes nothing. Both commands always exit 0.
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

NAMESPACE = "cslib-frontier/lake-packages"
TARGET = Path(".lake/packages")
SCRATCH = Path("/mnt/lake-packages-scratch")
MARKER_SUFFIX = ".complete"
KEY = re.compile(r"lake-packages-[A-Za-z0-9._-]+")


def output(**values) -> None:
    lines = "".join(f"{name}={str(value).lower()}\n" for name, value in values.items())
    print(lines, end="")
    if path := os.environ.get("GITHUB_OUTPUT"):
        with open(path, "a", encoding="utf-8") as stream:
            stream.write(lines)


def locate():
    """The copy and its marker for PACKAGES_KEY, or a reason why the volume is not usable."""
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


def listing(root: Path) -> str:
    """A digest of every path under `root` with its kind, size, modification time and link."""
    digest = hashlib.sha256()
    pending = [root]
    while pending:
        with os.scandir(pending.pop()) as entries:
            for entry in sorted(entries, key=lambda entry: entry.name):
                status = entry.stat(follow_symlinks=False)
                link = os.readlink(entry.path) if entry.is_symlink() else ""
                digest.update(f"{os.path.relpath(entry.path, root)}\0{status.st_mode}\0"
                              f"{status.st_size}\0{status.st_mtime_ns}\0{link}\n".encode())
                if entry.is_dir(follow_symlinks=False):
                    pending.append(Path(entry.path))
    return digest.hexdigest()


def sudo(*command) -> None:
    subprocess.run(["sudo", *map(str, command)], check=True)


class Mounts:
    """The mounts on a runner; tests substitute plain directories."""

    def bind(self, source: Path, target: Path) -> None:
        sudo("mount", "--bind", source, target)

    def unmount(self, target: Path) -> None:
        sudo("umount", target)

    def copy(self, source: Path, target: Path) -> None:
        subprocess.run(["cp", "-a", f"{source}/.", str(target)], check=True)

    def overlay(self, lower: Path, target: Path) -> None:
        """`lower` read-only under `target`, with the job's writes in a tmpfs.

        `lake build` links or re-marks about 73,000 dependency outputs. With `metacopy=on` the
        tmpfs takes only their metadata (144 MB in a probe); without it, 4.9 GB of file data."""
        sudo("mkdir", "-p", SCRATCH)
        sudo("mount", "-t", "tmpfs", "-o", "size=50%", "tmpfs", SCRATCH)
        sudo("install", "-d", "-o", os.getuid(), "-g", os.getgid(),
             SCRATCH / "upper", SCRATCH / "work")
        sudo("mount", "-t", "overlay", "overlay", "-o",
             f"lowerdir={lower},upperdir={SCRATCH / 'upper'},workdir={SCRATCH / 'work'},metacopy=on",
             target)


def remove(path: Path) -> None:
    if path.is_dir() and not path.is_symlink():
        shutil.rmtree(path)
    else:
        path.unlink(missing_ok=True)


def attach(target: Path = TARGET, mounts=None) -> int:
    mounts = mounts or Mounts()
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
                remove(other)
        sealed = marker.read_text().split() if marker.is_file() and entry.is_dir() else []
        hit = len(sealed) > 1 and sealed[0] == listing(entry)
        if marker.exists() and not hit:
            print(f"::warning title=Cache volume discarded::{entry.name} no longer matches its "
                  "seal; restoring from the Actions cache.")
        target.mkdir(parents=True, exist_ok=True)
        if hit:
            mounts.overlay(entry, target)
        else:
            # An unsealed copy is what a failed or canceled fill left behind.
            marker.unlink(missing_ok=True)
            remove(entry)
            entry.mkdir()
            mounts.bind(entry, target)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"::warning title=Cache volume not attached::{error}")
        output(attached=False, hit=False)
        return 0
    print(f"{target} reads {entry}, sealed by {' '.join(sealed[1:])}; writes stay in this job."
          if hit else f"{target} is {entry}, empty, for the Actions cache restore to fill.")
    output(attached=True, hit=hit)
    return 0


def seal(target: Path = TARGET, mounts=None) -> int:
    mounts = mounts or Mounts()
    located, problem = locate()
    if located is None:
        print(f"Nothing to seal: {problem}.")
        output(sealed=False)
        return 0
    entry, marker = located
    restored = os.environ.get("RESTORED") == "true"
    try:
        # From here on, nothing reaches the copy through `.lake/packages`.
        mounts.unmount(target)
        if restored and entry.is_dir() and any(entry.iterdir()):
            marker.write_text(f"{listing(entry)} run {os.environ.get('GITHUB_RUN_ID', '?')} "
                              f"at {os.environ.get('GITHUB_SHA', '?')}\n")
            try:
                mounts.overlay(entry, target)
            except (OSError, subprocess.CalledProcessError) as error:
                # The restore went to the volume, so this job's packages have to come from it.
                print(f"::warning title=Cache volume overlay failed::{error}; copying instead.")
                mounts.copy(entry, target)
            print(f"Sealed {entry}; {target} has its contents and writes stay in this job.")
            output(sealed=True)
            return 0
        print("The Actions cache did not supply the packages; deleting the volume's copy.")
        remove(entry)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"::warning title=Cache volume not sealed::{error}")
        # Without the overlay the job has no packages from the volume, and a copy that may still
        # be mounted writable must not be reused.
        try:
            marker.unlink(missing_ok=True)
        except OSError as failure:
            print(f"::warning title=Cache volume marker not removed::{failure}")
    output(sealed=False)
    return 0


if __name__ == "__main__":
    commands = {"attach": attach, "seal": seal}
    if len(sys.argv) != 2 or sys.argv[1] not in commands:
        raise SystemExit("usage: cache_volume.py attach|seal")
    raise SystemExit(commands[sys.argv[1]]())
