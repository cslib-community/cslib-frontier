"""Report what a job finds on its runner's cache volume (#12122). Never fails the job."""

import json
import math
import os
from pathlib import Path
import re
import sys
import tempfile
import time

MAIN_REF = "refs/heads/main"
MAX_MERGE_GROUP_FILES = 64
_SAFE_NAME_RE = re.compile(r"[^A-Za-z0-9_.-]+")


def _safe_entry_name(raw: str) -> str:
    """Sanitize a run identifier into a single non-hidden filename inside `merge-group/`."""
    cleaned = _SAFE_NAME_RE.sub("_", raw).lstrip(".")[:128]
    return cleaned or "run"


def _write_json_atomic(path: Path, payload: dict) -> None:
    """Write `payload` to `path` via a unique same-directory temporary file and `os.replace`."""
    text = json.dumps(payload)
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w", encoding="utf-8", dir=path.parent,
            prefix=f".{path.name}.", suffix=".tmp", delete=False,
        ) as handle:
            tmp_path = Path(handle.name)
            handle.write(text)
            handle.flush()
        os.replace(tmp_path, path)
    except BaseException:
        if tmp_path is not None:
            tmp_path.unlink(missing_ok=True)
        raise


def _touch_and_prune_merge_group(queue: Path, run: str,
                                 limit: int | None = None) -> None:
    """Create a symlink-safe marker file for `run` and bound `queue` to `limit` entries."""
    if limit is None:
        limit = MAX_MERGE_GROUP_FILES
    if queue.is_symlink():
        return
    queue.mkdir(parents=True, exist_ok=True)
    if queue.is_symlink():
        return
    target = queue / _safe_entry_name(run)
    fd = os.open(target, os.O_WRONLY | os.O_CREAT | getattr(os, "O_NOFOLLOW", 0), 0o644)
    try:
        if os.utime in os.supports_fd:
            os.utime(fd, None)
    finally:
        os.close(fd)
    if limit < 1:
        return
    entries: list[tuple[int, str, Path]] = []
    for entry in queue.iterdir():
        if entry.name.startswith("."):
            continue
        try:
            mtime = entry.lstat().st_mtime_ns
        except OSError:
            continue
        entries.append((mtime, entry.name, entry))
    if len(entries) <= limit:
        return
    entries.sort(key=lambda item: (item[0], item[1]))
    excess = len(entries) - limit
    removed = 0
    for _, _, entry in entries:
        if removed >= excess:
            break
        if entry == target:
            continue
        try:
            entry.unlink(missing_ok=True)
            removed += 1
        except OSError:
            continue


def probe(env, now):
    result = {"event": env.get("GITHUB_EVENT_NAME"), "sha": env.get("GITHUB_SHA"),
              "run": f"{env.get('GITHUB_RUN_ID')}-{env.get('GITHUB_RUN_ATTEMPT')}",
              "volume": False, "marker": None, "merge_group_files": 0}
    volume = Path(env.get("NSC_CACHE_PATH") or "/cache")
    if not volume.is_dir():
        return result
    result["volume"] = True
    directory = volume / "cslib-frontier-probe"
    if directory.is_symlink():
        return result
    marker = directory / "main.json"
    queue = directory / "merge-group"
    try:
        if not marker.is_symlink() and marker.is_file():
            found = json.loads(marker.read_text(encoding="utf-8"))
            if (isinstance(found, dict)
                    and isinstance(found.get("time"), (int, float))
                    and not isinstance(found.get("time"), bool)
                    and math.isfinite(found["time"])
                    and isinstance(found.get("run"), str)
                    and (found.get("sha") is None or isinstance(found.get("sha"), str))):
                result["marker"] = {"sha": found["sha"], "run": found["run"],
                                    "age_s": round(now - found["time"])}
    except (OSError, ValueError, KeyError, TypeError):
        pass
    if queue.is_dir() and not queue.is_symlink():
        result["merge_group_files"] = sum(
            1 for entry in queue.iterdir() if not entry.name.startswith(".")
        )
    if result["event"] == "push" and env.get("GITHUB_REF") == MAIN_REF:
        directory.mkdir(parents=True, exist_ok=True)
        if not directory.is_symlink():
            _write_json_atomic(marker, {"sha": result["sha"], "run": result["run"], "time": now})
    elif result["event"] == "merge_group":
        _touch_and_prune_merge_group(queue, result["run"])
    return result


def main():
    try:
        result = probe(os.environ, time.time())
    except Exception as error:  # noqa: BLE001 - a measurement must not fail the job
        result = {"error": repr(error)}
    print("CACHE_VOLUME_PROBE " + json.dumps(result, sort_keys=True), flush=True)
    if result.get("merge_group_files"):
        print("::warning title=Cache volume probe::A file written by a merge-group job is "
              "visible on the cache volume (#12122).", flush=True)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        try:
            with open(summary, "a", encoding="utf-8") as output:
                output.write(f"Cache volume probe: `{json.dumps(result, sort_keys=True)}`\n")
        except OSError:
            pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
