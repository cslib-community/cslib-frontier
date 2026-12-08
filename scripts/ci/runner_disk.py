"""Sample available space through a hosted Lean job to calibrate its SDK cleanup threshold."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import time


def free_bytes():
    return shutil.disk_usage("/").free


def _read_bytes_file(path: Path) -> int | None:
    """Read a non-negative integer byte count from `path`, or return `None` if missing/corrupt."""
    try:
        value = int(path.read_text(encoding="utf-8").strip())
    except (OSError, ValueError):
        return None
    return value if value >= 0 else None


def record(directory):
    free = free_bytes()
    low = directory / "minimum"
    current = _read_bytes_file(low)
    if current is None or free < current:
        if current is None:
            print(f"runner_disk: warning: resetting missing or corrupt {low}", file=sys.stderr)
        directory.mkdir(parents=True, exist_ok=True)
        pending = directory / "minimum.tmp"
        pending.write_text(str(free), encoding="utf-8")
        pending.replace(low)


def main(argv=None):
    args = sys.argv[1:] if argv is None else list(argv)
    if len(args) != 1:
        raise ValueError("Expected one measurement mode: start, sample, or report")
    mode = args[0]
    if mode not in ("start", "sample", "report"):
        raise ValueError(f"Unknown measurement mode: {mode}")
    directory = Path(os.environ["RUNNER_TEMP"]) / "lean-disk-sample"
    if mode == "start":
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "stop").unlink(missing_ok=True)
        initial = str(free_bytes())
        for name in ("initial", "minimum"):
            (directory / name).write_text(initial, encoding="utf-8")
        subprocess.Popen([sys.executable, __file__, "sample"], stdin=subprocess.DEVNULL,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                         start_new_session=True)
    elif mode == "sample":
        while not (directory / "stop").exists():
            record(directory)
            time.sleep(5)
    else:
        if not directory.is_dir():
            print(
                f"runner_disk: skipping report: sample directory {directory} does not exist "
                "(was `start` run?)",
                file=sys.stderr,
            )
            return
        (directory / "stop").touch()
        initial_path = directory / "initial"
        minimum_path = directory / "minimum"
        initial = _read_bytes_file(initial_path)
        sampled_minimum = _read_bytes_file(minimum_path)
        if initial is None or sampled_minimum is None:
            bad = [
                str(path)
                for path, val in ((initial_path, initial), (minimum_path, sampled_minimum))
                if val is None
            ]
            print(
                f"runner_disk: skipping report: missing or corrupt sample file(s): {', '.join(bad)}",
                file=sys.stderr,
            )
            return
        minimum = min(free_bytes(), sampled_minimum)
        summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
        if not summary_path:
            print("runner_disk: skipping report: GITHUB_STEP_SUMMARY is not set", file=sys.stderr)
            return
        with open(summary_path, "a", encoding="utf-8") as summary:
            print(f"Lean runner disk after setup: {initial / 2**30:.1f} GiB free. "
                  f"Minimum sampled free space: {minimum / 2**30:.1f} GiB. "
                  f"Largest sampled decrease: {(initial - minimum) / 2**30:.1f} GiB "
                  "(five-second samples).", file=summary)


if __name__ == "__main__":
    main()
