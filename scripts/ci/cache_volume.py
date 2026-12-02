#!/usr/bin/env python3
"""Serve `.lake/packages` to merge-group jobs from the runner's cache volume (#10370).

A Namespace runner whose profile has a cache volume mounts it at `$NSC_CACHE_PATH`. A job starts
with the contents some earlier job left there, or with an empty volume: the provider does not
promise either, and commits a job's writes only when the job succeeds
(scripts/cache/README.md).

    cache_volume.py digest   on `main`, right after an exact Actions cache restore of the packages
    cache_volume.py attach   in a merge group, before that restore
    cache_volume.py seal     in a merge group, right after it, when `attach` reported no hit

Merge-group jobs can write to the volume, so nothing on it is trusted by itself. `digest` writes
a SHA-256 over the contents of `.lake/packages` to `.lake/packages-digest/sha256` on every push
to `main`, which saves it as a new Actions cache entry whenever it differs from the newest one
(`changed=true`); a merge group can read those entries and cannot add to them. The
volume's copy is `<volume>/cslib-frontier/lake-packages/<PACKAGES_KEY>`:

- `attach` computes the copy's digest. If it equals the one from `main`, the copy becomes the
  read-only lower layer of an overlay on `.lake/packages`, and whatever the job writes there goes
  to a tmpfs that ends with the job. Outputs: `attached=true`, `hit=true`.
- Otherwise `attach` empties the copy and bind-mounts it, so that the Actions cache restore, the
  only step that runs before `seal`, unpacks straight onto the volume (`hit=false`). `seal`
  unmounts it. If RESTORED is `true`, `seal` mounts the copy as on a hit: this job unpacked it,
  so it uses it whatever its digest, and later jobs use it only if it has `main`'s. Otherwise
  the copy is deleted and the job continues with an empty local `.lake/packages`, as without a
  volume.

Directories of other keys are deleted first, so the volume holds one set of packages. Without a
volume, without a digest from `main`, with an unusable key or when `.lake/packages` already has
contents, `attach` reports `attached=false` and changes nothing. `attach` and `seal` always
exit 0.
"""
import hashlib
import os
import re
import shutil
import stat
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

NAMESPACE = "cslib-frontier/lake-packages"
TARGET = Path(".lake/packages")
DIGEST = Path(".lake/packages-digest/sha256")
SCRATCH = Path("/mnt/lake-packages-scratch")
KEY = re.compile(r"lake-packages-[A-Za-z0-9._-]+")
SHA256 = re.compile(r"[0-9a-f]{64}")
SHA256_LINE = re.compile(rb"[0-9a-f]{64}  ")


def output(**values) -> None:
    lines = "".join(f"{name}={str(value).lower()}\n" for name, value in values.items())
    print(lines, end="")
    if path := os.environ.get("GITHUB_OUTPUT"):
        with open(path, "a", encoding="utf-8") as stream:
            stream.write(lines)


def hash_files(root: Path, files: list[str]) -> list[bytes]:
    """One `sha256sum` line for each of `files`, relative to `root`, from one process."""
    names = b"".join(os.fsencode(name) + b"\0" for name in files)
    hashed = subprocess.run(["xargs", "-0", "-n", "256", "sha256sum", "-z", "--"], input=names,
                            cwd=root, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return hashed.stdout.split(b"\0")[:-1]


def file_digests(root: Path, files: list[str]) -> list[bytes]:
    """One `sha256sum` line for each of `files`, relative to `root`, in any order."""
    workers = os.cpu_count() or 1
    try:
        # Sixteen processes hash the 8.3 GB of packages in seconds; one Python process does not.
        # Each has its own pipe: processes that share one interleave their lines.
        batches = [files[index::workers] for index in range(workers)]
        with ThreadPoolExecutor(workers) as pool:
            parts = pool.map(lambda batch: hash_files(root, batch), filter(None, batches))
            lines = [line for part in parts for line in part]
        if sorted(line[66:] for line in lines) == sorted(map(os.fsencode, files)) and all(
                SHA256_LINE.match(line) for line in lines):
            return lines
    except (OSError, subprocess.CalledProcessError):
        pass
    lines = []
    for name in files:
        with open(root / name, "rb") as stream:
            content = hashlib.file_digest(stream, "sha256").hexdigest()
        lines.append(f"{content}  ".encode() + os.fsencode(name))
    return lines


def manifest(root: Path) -> list[bytes]:
    """One line for every path under `root`: file contents and whether a file is executable,
    link targets and directory names. Modification times and ownership are left out."""
    lines, files, pending = [], [], [""]
    while pending:
        directory = pending.pop()
        with os.scandir(root / directory) as entries:
            for entry in entries:
                name = os.path.join(directory, entry.name)
                mode = entry.stat(follow_symlinks=False).st_mode
                if stat.S_ISLNK(mode):
                    lines.append(os.fsencode(f"link {name}\0{os.readlink(root / name)}"))
                elif stat.S_ISDIR(mode):
                    lines.append(os.fsencode(f"directory {name}"))
                    pending.append(name)
                elif stat.S_ISREG(mode):
                    files.append(name)
                    if mode & 0o111:
                        lines.append(os.fsencode(f"executable {name}"))
                else:
                    lines.append(os.fsencode(f"other {name}"))
    return sorted(lines + file_digests(root, files))


def digest(root: Path) -> str:
    """A SHA-256 over the manifest of `root`."""
    return hashlib.sha256(b"\n".join(manifest(root))).hexdigest()


def trusted(path: Path):
    """The digest that `main` recorded, or None."""
    try:
        text = path.read_text().strip()
    except OSError:
        return None
    return text if SHA256.fullmatch(text) else None


def locate():
    """The volume's copy for PACKAGES_KEY, or a reason why the volume is not usable."""
    volume = os.environ.get("NSC_CACHE_PATH", "")
    key = os.environ.get("PACKAGES_KEY", "")
    if not volume:
        return None, "this runner has no cache volume (NSC_CACHE_PATH is unset)"
    if not os.path.isdir(volume) or not os.access(volume, os.W_OK | os.X_OK):
        return None, f"{volume} is not a writable directory"
    if not KEY.fullmatch(key):
        return None, f"PACKAGES_KEY is not a packages key: {key!r}"
    return Path(volume) / NAMESPACE / key, None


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
             f"lowerdir={lower},upperdir={SCRATCH / 'upper'},workdir={SCRATCH / 'work'},"
             "metacopy=on", target)


def remove(path: Path) -> None:
    if path.is_dir() and not path.is_symlink():
        shutil.rmtree(path)
    else:
        path.unlink(missing_ok=True)


def record(source: Path = TARGET, destination: Path = DIGEST) -> int:
    """`digest`: write the digest of `source` for `main` to save, and report whether it differs
    from the newest record, which the workflow restored to `destination`."""
    value, known = digest(source), trusted(destination)
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(value + "\n")
    print(f"{source}: sha256 {value}; " + ("as recorded." if value == known else
                                           f"the record had {known}, saving a new one."))
    output(changed=value != known)
    return 0


def attach(target: Path = TARGET, mounts=None, record_file: Path = DIGEST) -> int:
    mounts = mounts or Mounts()
    entry, problem = locate()
    expected = trusted(record_file)
    if entry is not None and expected is None:
        problem = f"there is no packages digest from `main` at {record_file}"
    if problem:
        print(f"Not using a cache volume: {problem}.")
        output(attached=False, hit=False)
        return 0
    try:
        if target.is_symlink() or (target.exists() and any(target.iterdir())):
            print(f"Not using the cache volume: {target} already has contents.")
            output(attached=False, hit=False)
            return 0
        entry.parent.mkdir(parents=True, exist_ok=True)
        for other in entry.parent.iterdir():
            if other != entry:
                print(f"Deleting {other.name} from the cache volume.")
                remove(other)
        found = digest(entry) if entry.is_dir() and not entry.is_symlink() else None
        hit = found == expected
        if entry.is_dir() and any(entry.iterdir()) and not hit:
            print(f"::warning title=Cache volume discarded::{entry.name} has sha256 {found}, "
                  f"not {expected} from `main`; restoring from the Actions cache.")
        target.mkdir(parents=True, exist_ok=True)
        if hit:
            mounts.overlay(entry, target)
        else:
            remove(entry)
            entry.mkdir()
            mounts.bind(entry, target)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"::warning title=Cache volume not attached::{error}")
        output(attached=False, hit=False)
        return 0
    print(f"{target} reads {entry} (sha256 {expected}, as on `main`); writes stay in this job."
          if hit else f"{target} is {entry}, empty, for the Actions cache restore to fill.")
    output(attached=True, hit=hit)
    return 0


def seal(target: Path = TARGET, mounts=None, record_file: Path = DIGEST) -> int:
    mounts = mounts or Mounts()
    entry, problem = locate()
    if entry is None:
        print(f"Nothing to seal: {problem}.")
        output(sealed=False)
        return 0
    expected = trusted(record_file)
    try:
        # From here on, nothing reaches the copy through `.lake/packages`.
        mounts.unmount(target)
        if os.environ.get("RESTORED") != "true":
            print("The Actions cache did not supply the packages; deleting the volume's copy.")
            remove(entry)
            output(sealed=False)
            return 0
        found = digest(entry)
        if found != expected:
            # `main` saved the packages entry again; its next push records the new digest. This
            # job unpacked the copy itself, so it uses it; later jobs will not, until then.
            print(f"::warning title=Packages digest mismatch::The restored packages have sha256 "
                  f"{found}, not {expected} from `main`. The next push to `main` records the "
                  "digest again; until then merge groups download the packages.")
        try:
            mounts.overlay(entry, target)
            print(f"{target} reads {entry} (sha256 {found}); writes stay in this job.")
            output(sealed=found == expected)
            return 0
        except (OSError, subprocess.CalledProcessError) as error:
            print(f"::warning title=Cache volume overlay failed::{error}")
        # The restore went to the volume, so this job's packages have to come from there.
        mounts.copy(entry, target)
        remove(entry)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"::warning title=Cache volume not sealed::{error}")
    output(sealed=False)
    return 0


if __name__ == "__main__":
    commands = {"digest": record, "attach": attach, "seal": seal}
    if len(sys.argv) != 2 or sys.argv[1] not in commands:
        raise SystemExit("usage: cache_volume.py digest|attach|seal")
    raise SystemExit(commands[sys.argv[1]]())
