"""Keep `.lake` on the runner's cache volume (#12122, #10370). Never fails the job.

`attach` bind-mounts `<volume>/cslib-frontier-lake/<key>/lake` at `.lake`, where `<key>` names the
toolchain and manifest, and reports whether an earlier job left a complete copy there. `seal`
marks the copy complete after a successful build and `detach` unmounts it. Pushes to `main` do
all three. A merge group attaches with `LAKE_VOLUME_READ_ONLY=true`: it uses a complete copy and
otherwise leaves the volume as it found it.
scripts/cache/README.md describes the layout.
"""

import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

MARKER = "complete.json"
# A build handoff unpacks a second `.lake/build` (18.6 GB on December 8, 2026) next to the first.
DEFAULT_MIN_FREE_GIB = 30
GIB = 2**30


def _remove(path: Path) -> None:
    if path.is_symlink() or path.is_file():
        path.unlink()
    elif path.exists():
        shutil.rmtree(path)


def _directory(env) -> Path | None:
    """The directory for this toolchain and manifest, or None without a volume or a key."""
    key = env.get("LAKE_VOLUME_KEY") or ""
    volume = Path(env.get("NSC_CACHE_PATH") or "/cache")
    if not key or "/" in key or key.startswith(".") or not volume.is_dir():
        return None
    return volume / "cslib-frontier-lake" / key


def _read_marker(path: Path, now: float) -> dict | None:
    try:
        found = json.loads(path.read_text(encoding="utf-8"))
        written = found["time"]
        if isinstance(written, bool) or not math.isfinite(written):
            return None
        return {"sha": str(found["sha"]), "run": str(found["run"]), "age_s": round(now - written)}
    except (OSError, ValueError, KeyError, TypeError):
        return None


def _remove_transients(source: Path) -> None:
    """Delete Lake's artifact cache and what an interrupted handoff left in `.lake`."""
    for path in [source / "artifact-cache", *source.glob("handoff-*")]:
        _remove(path)


def _bind_mount(source: Path, target: Path) -> None:
    subprocess.run(["sudo", "mount", "--bind", str(source), str(target)], check=True)


def _unmount(target: Path) -> None:
    subprocess.run(["sudo", "umount", str(target)], check=True)


def _dot_lake(env) -> Path:
    return Path(env.get("GITHUB_WORKSPACE") or ".").resolve() / ".lake"


def attach(env, now: float, mount=_bind_mount, unmount=_unmount) -> dict:
    result = {"attached": False, "hit": False, "marker": None}
    directory = _directory(env)
    if directory is None:
        return result
    volume = directory.parents[1]
    source = directory / "lake"
    # A merge group cannot commit the volume, so it uses a complete copy or nothing.
    read_only = env.get("LAKE_VOLUME_READ_ONLY") == "true"
    if not read_only:
        # What the probe of #12122 left behind.
        _remove(volume / "cslib-frontier-probe")
        # One toolchain and manifest at a time, so the volume stays within its size.
        if directory.parent.is_symlink():
            _remove(directory.parent)
        directory.parent.mkdir(exist_ok=True)
        for other in directory.parent.iterdir():
            if other.name != directory.name:
                _remove(other)
    if not directory.is_symlink() and (source / "packages").is_dir():
        result["marker"] = _read_marker(directory / MARKER, now)
    if result["marker"] is None:
        if read_only:
            return result
        _remove(directory)
    source.mkdir(parents=True, exist_ok=True)
    # Lake hard-links its artifact cache into `.lake/build`, so the cache sits under the same
    # mount and starts empty, as on a runner without a volume; otherwise it would keep every
    # replaced build alive.
    _remove_transients(source)
    free = shutil.disk_usage(volume).free
    result["free_gib"] = round(free / GIB, 1)
    if free < float(env.get("LAKE_VOLUME_MIN_FREE_GIB") or DEFAULT_MIN_FREE_GIB) * GIB:
        result["low_space"] = True
        return result
    lake = _dot_lake(env)
    lake.mkdir(exist_ok=True)
    if any(lake.iterdir()):
        return result
    mount(source, lake)
    if not read_only:
        try:
            # The marker returns only after this job's build succeeds.
            (directory / MARKER).unlink(missing_ok=True)
        except BaseException:
            unmount(lake)
            raise
    result["lake_cache_dir"] = str(lake / "artifact-cache")
    result["attached"] = True
    result["hit"] = result["marker"] is not None
    return result


def seal(env, now: float) -> dict:
    directory = _directory(env)
    if directory is None or not (directory / "lake" / "packages").is_dir():
        return {"sealed": False}
    _remove_transients(directory / "lake")
    payload = {"sha": env.get("GITHUB_SHA"), "time": now,
               "run": f"{env.get('GITHUB_RUN_ID')}-{env.get('GITHUB_RUN_ATTEMPT')}"}
    pending = directory / (MARKER + ".tmp")
    pending.write_text(json.dumps(payload), encoding="utf-8")
    pending.replace(directory / MARKER)
    usage = shutil.disk_usage(directory.parents[1])
    return {"sealed": True, "used_gib": round(usage.used / GIB, 1),
            "free_gib": round(usage.free / GIB, 1)}


def detach(env, unmount=_unmount) -> dict:
    unmount(_dot_lake(env))
    return {"detached": True}


def _hashes(path: Path) -> bytes:
    """What Lake compares: a `.hash` file, or a trace's input hash and outputs without its log."""
    content = path.read_bytes()
    if path.suffix == ".trace":
        try:
            trace = json.loads(content)
            return json.dumps([trace["depHash"], trace.get("outputs")], sort_keys=True).encode()
        except (ValueError, KeyError, TypeError):
            pass
    return content


def digest(env, when: str, clock=time.monotonic) -> dict:
    """One digest per package in `.lake/packages`, over the hashes under its `.lake/build`."""
    start = clock()
    packages, files = {}, 0
    root = _dot_lake(env) / "packages"
    for package in sorted(root.iterdir()) if root.is_dir() else []:
        build = package / ".lake" / "build"
        found = sorted(path for suffix in ("hash", "trace") for path in build.rglob(f"*.{suffix}")
                       if path.is_file())
        if not found:
            continue
        state = hashlib.sha256()
        for path in found:
            content = _hashes(path)
            state.update(f"{path.relative_to(build)}\0{len(content)}\0".encode() + content)
        packages[package.name] = state.hexdigest()[:16]
        files += len(found)
    whole = hashlib.sha256(json.dumps(packages, sort_keys=True).encode()).hexdigest()[:16]
    return {"when": when, "digest": whole, "files": files, "packages": packages,
            "seconds": round(clock() - start, 1)}


def _append(variable: str, lines: list[str]) -> None:
    path = os.environ.get(variable)
    if path:
        with open(path, "a", encoding="utf-8") as output:
            output.write("".join(line + "\n" for line in lines))


def main() -> int:
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    try:
        if mode == "attach":
            result = attach(os.environ, time.time())
        elif mode == "seal":
            result = seal(os.environ, time.time())
        elif mode == "detach":
            result = detach(os.environ)
        elif mode == "digest":
            result = digest(os.environ, sys.argv[2] if len(sys.argv) > 2 else "")
        else:
            raise ValueError(f"Unknown mode: {mode!r}")
    except Exception as error:  # noqa: BLE001 - the volume is optional
        result = {"error": repr(error)}
    print("LAKE_VOLUME " + json.dumps(result, sort_keys=True), flush=True)
    if result.get("low_space"):
        print(f"::warning title=Lake cache volume::{result['free_gib']} GiB free on the cache "
              "volume; not using it. Enlarge the volume (scripts/cache/README.md).", flush=True)
    if result.get("attached"):
        _append("GITHUB_ENV", [f"LAKE_CACHE_DIR={result['lake_cache_dir']}"])
        _append("GITHUB_OUTPUT", ["attached=true", f"hit={str(result['hit']).lower()}"])
    _append("GITHUB_STEP_SUMMARY", [f"Lake cache volume ({mode}): "
                                    f"`{json.dumps(result, sort_keys=True)}`"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
